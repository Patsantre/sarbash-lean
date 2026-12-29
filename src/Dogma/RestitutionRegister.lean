import Dogma.RestitutionTimingTests
set_option autoImplicit false
namespace Dogma.One.History.Register
open Priority



structure Receipt where
  purpose : Key
  act : Item Delivery
  deriving DecidableEq, Repr

inductive Reply where
  | noSource | noPact | duplicate | assessed (r : Result)
  deriving DecidableEq, Repr

def select (ps : List (Item Pact)) (k : Key) (t : Moment) :=
  ps.filter (fun a => a.uid == k && a.time.through t)

theorem selected (ps k t a) :
    a ∈ select ps k t ↔ a ∈ ps ∧ a.uid=k ∧ a.time.through t=true := by
  simp [select,List.mem_filter]

def visible (r : Receipt) (k : Key) (t : Moment) :=
  if r.act.time.through t && r.purpose == k then some r.act else none



def belongs (x : Item Delivery) (a : Item Pact) :=
  x.uid != a.uid && a.deal == x.deal && a.what.receipt == x.uid &&
    a.what.first == x.what.giver && a.what.second == x.what.recipient &&
    x.time.earlier a.time

theorem belongs_iff (x a) : belongs x a=true ↔
    x.uid≠a.uid ∧ a.deal=x.deal ∧ a.what.receipt=x.uid ∧
    a.what.first=x.what.giver ∧ a.what.second=x.what.recipient ∧ x.time.earlier a.time=true := by
  simp [belongs,and_assoc]

def examine (x : Item Delivery) (q : Inquiry) (a : Item Pact)
    (payment : Option (Item Delivery)) (t : Moment) :=
  if belongs x a then consider x q a payment t else Result.malformed

theorem examination (x q a y t u) : examine x q a y t=.ended u ↔ consider x q a y t=.ended u := by
  cases h : belongs x a
  · cases y with
    | none => simp [examine,h,agreementOnly]
    | some b =>
      simp only [examine,h,Bool.false_eq_true,if_false,reported]
      constructor
      · intro k; contradiction
      rintro ⟨_,_,p,_⟩
      unfold settle at p
      split at p
      · rename_i k
        obtain ⟨i,_,_,j,l,m,n,r,_⟩ := (connected_iff ..).mp k
        have := (belongs_iff ..).mpr ⟨i,j,l,m,n,r⟩
        simp [h] at this
      · contradiction
  · simp [examine,h]

def review (x : Item Delivery) (q : Inquiry) (ps : List (Item Pact))
    (k : Key) (r : Receipt) (t : Moment) : Reply :=
  if !x.time.through t then .noSource
  else match select ps k t with
    | [] => .noPact
    | [a] => .assessed (examine x q a (visible r k t) t)
    | _ => .duplicate

theorem futurePact (x q ps k r t) (a : Item Pact) (later : a.time.through t=false) :
    review x q (a::ps) k r t = review x q ps k r t := by
  simp [review,select,List.filter,later]

theorem futureReceipt (x q ps k t) (r s : Receipt)
    (hr : r.act.time.through t=false) (hs : s.act.time.through t=false) :
    review x q ps k r t = review x q ps k s t := by
  simp [review, visible, hr, hs]

theorem closed (x q ps k r t u) :
    review x q ps k r t = .assessed (.ended u) ↔
    x.time.through t=true ∧ r.purpose=k ∧ r.act.time.through t=true ∧
    ∃ a, select ps k t=[a] ∧ x.what.giver≠x.what.recipient ∧
      0<x.what.units ∧ settle x q a r.act t=some 0 ∧ r.act.time=u := by
  cases vis : x.time.through t
  · simp [review,vis]
  cases h : select ps k t with
  | nil => simp [review,vis,h]
  | cons a rest =>
    cases rest with
    | cons => simp [review,vis,h]
    | nil =>
      by_cases d : r.act.time.through t=true
      · by_cases p : r.purpose=k
        · simp [review,vis,h,visible,p,d,examination,reported]
        simp [review,vis,h,visible,p,d,examination,agreementOnly]
      simp [review,vis,h,visible,d,examination,agreementOnly]

theorem named {x q ps k r t u}
    (good : review x q ps k r t = .assessed (.ended u)) :
    ∃ a ∈ ps, a.uid=r.purpose ∧ a.time.through u=true ∧ u.through t=true := by
  obtain ⟨_,p,_,a,ha,g,n,z,time⟩ := (closed ..).mp good
  have m := (selected ps k t a).mp (by rw [ha];simp)
  have hit := (reported ..).mpr ⟨g,n,z,time⟩
  exact ⟨a,m.1,m.2.1.trans p.symm,(noEarlier hit).1,(noEarlier hit).2.1⟩

theorem single {x q ps k l r t u v}
    (first : review x q ps k r t = .assessed (.ended u))
    (second : review x q ps l r t = .assessed (.ended v)) : k=l ∧ u=v := by
  obtain ⟨_,a,_,_,_,_,_,_,b⟩ := (closed ..).mp first
  obtain ⟨_,c,_,_,_,_,_,_,d⟩ := (closed ..).mp second
  exact ⟨a.symm.trans c,b.symm.trans d⟩

theorem protectedOnlyHere (x q ps k r t)
    (p : review x q ps k r t=.assessed .protectedInterest) :
    ∃ a ∈ ps, a.uid=k ∧ a.time.through t=true ∧ belongs x a=true ∧
      (a.what.accord.harmsOthers=true ∨ a.what.accord.harmsPublic=true) := by
  cases vis : x.time.through t
  · simp [review,vis] at p
  cases h : select ps k t with
  | nil => simp [review,vis,h] at p
  | cons a rest =>
    cases rest with
    | cons => simp [review,vis,h] at p
    | nil =>
      obtain ⟨m,b,c⟩ := (selected ps k t a).mp (by rw [h];simp)
      cases h1 : belongs x a
      · simp [review,vis,h,examine,h1] at p
      refine ⟨a,m,b,c,h1,?_⟩
      by_cases e : a.what.accord.harmsOthers=true ∨ a.what.accord.harmsPublic=true
      · exact e
      rw [←Bool.or_eq_true] at e
      simp [review,vis,h,examine,h1,consider,context,e] at p
      repeat' first | split at p | contradiction
      rename_i k
      rw [p] at k
      repeat' first | split at k | contradiction

def rival := {pact with uid:=55}
def harmful := {pact with what:={pact.what with accord:={agreement with harmsOthers:=true}}}
def trial (ps : List (Item Pact)) (k : Key) (t : Moment) :=
  review Gain.right gap ps k ⟨4,inLieu⟩ t

theorem competition :
    trial [pact] 4 ⟨1,0⟩ = .noSource ∧
    trial [harmful] 4 ⟨1,3⟩ = .noPact ∧
    trial [pact] 4 ⟨1,3⟩ = .noPact ∧
    trial [harmful] 4 ⟨2,1⟩ = .assessed .protectedInterest ∧
    trial [pact,rival] 4 ⟨5,0⟩ = .assessed .noTransfer ∧
    trial [pact,rival] 4 ⟨5,1⟩ = .assessed (.ended ⟨5,1⟩) ∧
    trial [pact,rival] 55 ⟨5,1⟩ = .assessed .noTransfer ∧
    trial [pact,harmful] 4 ⟨5,1⟩ = .duplicate := by decide

theorem foreign :
    trial [{harmful with deal:=18}] 4 ⟨2,1⟩=.assessed .malformed ∧
    trial [{pact with deal:=18}] 4 ⟨5,1⟩=.assessed .malformed ∧
    trial [{harmful with what:={harmful.what with receipt:=44}}] 4 ⟨2,1⟩=.assessed .malformed ∧
    trial [{harmful with what:={harmful.what with first:=99}}] 4 ⟨2,1⟩=.assessed .malformed ∧
    trial [{harmful with what:={harmful.what with second:=99}}] 4 ⟨2,1⟩=.assessed .malformed ∧
    trial [{harmful with uid:=3}] 3 ⟨2,1⟩=.assessed .malformed ∧
    trial [{harmful with time:=⟨1,3⟩}] 4 ⟨2,1⟩=.assessed .malformed ∧
    trial [harmful] 4 ⟨2,1⟩=.assessed .protectedInterest ∧
    trial [pact] 4 ⟨2,1⟩=.assessed .noTransfer := by decide

end Dogma.One.History.Register
