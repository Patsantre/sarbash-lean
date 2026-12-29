import Dogma.PaymentSeries
import Dogma.CompetingCreditors



set_option autoImplicit false
namespace Dogma.Amount
open Components

structure Debt where
  collection : Nat
  use : Nat
  body : Nat
  penalty : Nat := 0
  defaultInterest : Nat := 0
  loss : Nat := 0
  deriving Repr, DecidableEq

def Debt.parts (s : Debt) : Parts :=
  ⟨s.collection,s.use,s.body,s.penalty + s.defaultInterest + s.loss⟩

structure Agreement where
  forKey : Key
  debtor : Person
  creditor : Person
  ranking : Order
  deriving Repr, DecidableEq

def covers (b : Bond) (c : Agreement) : Bool :=
  c.forKey == b.key && c.debtor == b.debtor && c.creditor == b.creditor

inductive Reading where
  | fixedLast | allByAgreement
  deriving Repr, DecidableEq



def rank (r : Reading) (b : Bond) (a : Option Agreement) (_request : Option Sequence) :=
  match a with
  | none => ({} : Order)
  | some c =>
    if covers b c then
      match r with
      | .fixedLast => {c.ranking with sanction:=.last}
      | .allByAgreement => c.ranking
    else {}

def Selected (r : Reading) (b : Bond) (a : Option Agreement) (k : Order) : Prop :=
  match a with
  | none => k = {}
  | some c =>
    let applies := c.forKey = b.key ∧ c.debtor = b.debtor ∧ c.creditor = b.creditor
    (applies → k.order = c.ranking.order ∧
      ((r = .fixedLast ∧ k.sanction = .last) ∨
       (r = .allByAgreement ∧ k.sanction = c.ranking.sanction))) ∧ (¬applies → k = {})

theorem rank_iff (r : Reading) (b : Bond) (a : Option Agreement) (u : Option Sequence)
    (k : Order) : rank r b a u = k ↔ Selected r b a k := by
  cases a with
  | none => exact eq_comm
  | some c =>
    have h : covers b c = true ↔ c.forKey = b.key ∧
        c.debtor = b.debtor ∧ c.creditor = b.creditor := by simp [covers,and_assoc]
    cases k with
    | mk s t =>
      rcases c with ⟨i,d,p,⟨w,v⟩⟩
      cases r <;> unfold rank Selected <;> simp only [← h] <;>
        split <;> rename_i g <;> simp [g,eq_comm]

theorem unilateral (r : Reading) (b : Bond) (a : Option Agreement) (u v : Option Sequence) :
    rank r b a u = rank r b a v := by rfl

def credit (r : Reading) (b : Bond) (a : Option Agreement) (u : Option Sequence)
    (s : Debt) (t : Moment) (events : List (Item Delivery)) :=
  file (rank r b a u) s.parts b t events

theorem credit_iff (r : Reading) (b : Bond) (a : Option Agreement) (u : Option Sequence)
    (s : Debt) (t : Moment) (events : List (Item Delivery)) (z : Parts) :
    credit r b a u s t events = some z ↔ Trace.Admissible events ∧
    s.parts.total = b.units ∧ (∃ n, b.object = .money n) ∧ b.debtor ≠ b.creditor ∧ b.conduct = .doAct ∧
    ∃ k p x, Selected r b a k ∧ Received b t events p ∧ Applied k s.parts p x ∧
      rest s.parts x = z := by
  rw [credit,file_iff]
  simp only [← rank_iff r b a u]
  constructor
  · rintro ⟨i,j,l,d,c,p,x,w⟩
    exact ⟨i,j,l,d,c,_,p,x,rfl,w⟩
  · rintro ⟨i,j,l,d,c,_,p,x,rfl,w⟩
    exact ⟨i,j,l,d,c,p,x,w⟩



def Silent (s : Parts) (p : Nat) (x : Parts) :=
  Within x s ∧ x.total = min p s.total ∧
  (0 < x.charge + x.capital → x.costs = s.costs) ∧
  (0 < x.capital → x.charge = s.charge)

def finish (s : Parts) (p y : Nat) : Parts :=
  {distribute {s with late:=0} (p-y) with late:=y}

def possible (s : Parts) (p : Nat) :=
  ((throughZero (min s.late p)).filter fun y => decide (p-s.costs-s.charge-s.capital ≤ y ∨
    y = s.late)).map (finish s p)

theorem silent_iff (s : Parts) (p : Nat) (x : Parts) :
    x ∈ possible s p ↔ Silent s p x := by
  simp only [possible,List.mem_map,List.mem_filter,throughZero_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨y,⟨a,b⟩,rfl⟩
    simp only [Silent,Within,finish,distribute,Parts.total]
    omega
  · intro h
    refine ⟨x.late,?_,?_⟩
    · simp only [Silent,Within,Parts.total] at h
      omega
    · have e : distribute {s with late:=0} (p-x.late) = {x with late:=0} := by
        rw [ranked_iff]
        simp only [Silent,Within,Parts.total,Ranked] at *
        obtain ⟨a,b,c,d⟩ := h
        omega
      unfold finish
      rw [e]

def awarded : Debt := ⟨200,300,500,0,0,0⟩
def loan (n : Nat) : Bond := ⟨17,17,1,.agreement,2,1,.doAct,.money 1,n⟩
def event (uid pos units : Nat) : Item Delivery :=
  ⟨uid,17,⟨1,pos⟩,⟨17,2,1,.money 1,units⟩⟩
def first : Agreement := ⟨17,2,1,{order:=.capitalFirst}⟩
def m0942 (a : Option Agreement) (u : Option Sequence) (xs := [event 2 2 600]) :=
  credit .fixedLast (loan 1000) a u awarded ⟨1,3⟩ xs

theorem judgment :
    (applyPayment {} awarded.parts 600) = ⟨200,300,100,0⟩ ∧
    m0942 none none = some ⟨0,0,400,0⟩ ∧
    m0942 none (some .capitalFirst) = some ⟨0,0,400,0⟩ ∧
    m0942 (some first) none = some ⟨100,300,0,0⟩ ∧
    m0942 (some {first with forKey:=18}) none = some ⟨0,0,400,0⟩ ∧
    m0942 (some {first with creditor:=9}) none = some ⟨0,0,400,0⟩ ∧
    m0942 none none [event 2 2 200,event 3 3 400] = some ⟨0,0,400,0⟩ ∧
    m0942 none none [event 2 2 200,event 2 3 400] = none ∧
    m0942 none none [event 2 2 200,event 3 4 400] = some ⟨0,300,500,0⟩ ∧
    m0942 none none [{event 2 2 600 with what:=⟨17,2,9,.money 1,600⟩}] =
      some awarded.parts := by decide

theorem parties :
    let self := {loan 1000 with creditor:=2}
    let pay := {event 2 2 600 with what:=⟨17,2,2,.money 1,600⟩}
    credit .fixedLast self none none awarded ⟨1,3⟩ [pay]=none ∧
    credit .allByAgreement self (some {first with creditor:=2}) none awarded ⟨1,3⟩ [pay]=none ∧
    credit .fixedLast {loan 1000 with conduct:=.abstain} none none awarded ⟨1,3⟩ [event 2 2 600]=none ∧
    m0942 none none [pay]=some awarded.parts := by decide

def fine : Debt := {collection:=0,use:=0,body:=100,defaultInterest:=20}
def clause : Agreement := ⟨17,2,1,{sanction:=.first}⟩
def m0956 (r : Reading) (a : Option Agreement) :=
  credit r (loan 120) a none fine ⟨1,2⟩ [event 2 2 20]

theorem sanctions :
    m0956 .fixedLast (some clause) = some ⟨0,0,80,20⟩ ∧
    m0956 .allByAgreement (some clause) = some ⟨0,0,100,0⟩ ∧
    m0956 .allByAgreement none = some ⟨0,0,80,20⟩ ∧
    credit .fixedLast (loan 120) none none ⟨0,20,100,0,0,0⟩ ⟨1,2⟩ [event 2 2 20] =
      some ⟨0,0,100,0⟩ ∧
    (⟨0,0,20,0⟩ : Parts) ∈ possible fine.parts 20 ∧
    (⟨0,0,0,20⟩ : Parts) ∈ possible fine.parts 20 ∧
    (⟨0,0,7,13⟩ : Parts) ∈ possible fine.parts 20 ∧
    (⟨0,0,12,10⟩ : Parts) ∉ possible fine.parts 20 := by decide

def transfer (p fee : Nat) (k : Bool) :=
  (p+fee,(remains (if k then first.ranking else {}) limits p).capital)

theorem expense (p fee : Nat) :
    (transfer p fee false).2 = 35 - min (p-15) 35 ∧
    (transfer p fee true).2 = 35 - min p 35 := by
  constructor
  · change 35 - (distribute limits p).capital = _
    rw [principal]
  · rfl

theorem archive :
    transfer 14 2 false = (16,35) ∧ transfer 15 2 false = (17,35) ∧
    transfer 16 2 false = (18,34) ∧ transfer 25 2 true = (27,10) ∧
    transfer 49 0 false = (49,1) ∧ transfer 50 0 false = (50,0) ∧
    transfer 51 0 false = (51,0) ∧ moved 25 0 + (transfer 25 2 false).2 = 35 := by decide

end Dogma.Amount
