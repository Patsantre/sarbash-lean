import Dogma.TenderReview
import Dogma.CessionReceiptBalance

set_option autoImplicit false




namespace Dogma.Cession.WrongfulDemand
open Mail
open OwnDelivery.Tender.Later (earlier twice chain)

structure Ledger where
  initial : Right
  box : Box
  trail : List (Item Action)

def movement (f : OwnDelivery.File) : Ledger := ⟨f.initial,f.box,f.trail⟩

abbrev visible := OwnDelivery.Tender.Later.seen

def Ledger.read (l : Ledger) (u : Moment) := review l.initial l.box u l.trail

def Recorded (l : Ledger) (u : Moment) (s : State) : Prop :=
  Trace.Admissible (visible l.trail u) ∧
  History l.box (beginAt l.initial) (visible l.trail u) s

theorem read_iff (l u s) : Ledger.read l u = some s ↔ Recorded l u s :=
  Mail.checked ..


def snapshots (l : Ledger) (u t : Moment) : Option (State × State) :=
  (l.read u).bind fun s => (l.read t).bind fun z =>
    if u.through t && datesIn l.box u s.history && datesIn l.box t z.history
    then some (s,z) else none

def Slices (l : Ledger) (u t : Moment) (s z : State) : Prop :=
  Recorded l u s ∧ Recorded l t z ∧ u.through t = true ∧
  (∀ m ∈ s.history, ConsistentDates l.box m u) ∧
  (∀ m ∈ z.history, ConsistentDates l.box m t)

theorem snapshots_iff (l u t s z) :
    snapshots l u t = some (s,z) ↔ Slices l u t s z := by
  simp only [snapshots,Option.bind_eq_some,read_iff,Defects.if_result,
    Bool.and_eq_true,chainDates,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,a,_,b,⟨⟨c,d⟩,e⟩,rfl,rfl⟩
    exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨s,a,z,b,⟨⟨c,d⟩,e⟩,rfl,rfl⟩



theorem continuation {l u t s z} (h : Slices l u t s z) :
    ∃ ys rows, visible l.trail t = visible l.trail u ++ ys ∧
      History l.box s ys z ∧ detail l.box s ys = some (z,rows) ∧
      rows.map ReceiptLine.event = movements ys ∧
      s.current.b.units + s.toHolder + s.toOthers = l.initial.b.units ∧
      z.current.b.units + z.toHolder + z.toOthers = l.initial.b.units ∧
      z.current.b.units + reduced rows = s.current.b.units ∧
      s.ineffective + loose rows = z.ineffective ∧
      reduced rows + loose rows = cash ys := by
  obtain ⟨ys,eq⟩ := earlier h.2.1.1 u
  rw [twice _ _ _ h.2.2.1] at eq
  have p := (run_iff ..).mpr h.1.2
  have q := (run_iff ..).mpr h.2.1.2
  rw [eq,chain,p] at q
  have rest : run l.box s ys = some z := q
  have hist := (run_iff ..).mp rest
  have rows := (detail_state l.box s ys).trans rest
  cases g : detail l.box s ys with
  | none => simp [g] at rows
  | some pair =>
    obtain ⟨w,rs⟩ := pair
    have wz : w = z := by simpa [g] using rows
    subst w
    have a := (no_duplicate _ _ _ _ _ ((read_iff ..).mpr h.1)).1
    have b := (no_duplicate _ _ _ _ _ ((read_iff ..).mpr h.2.1)).1
    obtain ⟨credit,miss⟩ := detailTotals _ _ _ _ _ g
    have pay := (Mail.balance _ _ _ _ hist).2
    unfold paid at pay
    exact ⟨ys,rs,eq,hist,g,everyPayment _ _ _ _ _ g,a,b,by omega,miss,by omega⟩



structure Statement where
  signer : Person
  deal : Deal
  key : Key
  signed : Moment
  credited : Nat
  deriving DecidableEq, Repr

structure File where
  ledger : Ledger
  move : Move
  key : Key
  request : Item Dogma.Demand
  note : Option Statement


  term : Evidence

def acknowledges (f : File) (s : State) (a : Statement) :=
  a.signer == f.request.what.byWhom && a.deal == f.request.deal && a.key == f.key &&
  a.signed.earlier f.request.time && a.credited == s.toHolder + s.toOthers &&
  (f.ledger.read a.signed).any (fun w =>
    w.current == s.current && w.history == s.history &&
    a.credited == w.toHolder + w.toOthers)

def Knowledge (f : File) (s : State) : Prop :=
  ∃ a, f.note = some a ∧ a.signer = f.request.what.byWhom ∧
    a.deal = f.request.deal ∧ a.key = f.key ∧ a.signed.earlier f.request.time = true ∧
    a.credited = s.toHolder + s.toOthers ∧
    ∃ w, Recorded f.ledger a.signed w ∧ w.current = s.current ∧
      w.history = s.history ∧ a.credited = w.toHolder + w.toOthers

theorem knowledge_iff (f : File) (s : State) :
    f.note.any (acknowledges f s) = true ↔ Knowledge f s := by
  cases e : f.note with
  | none => simp [Knowledge,e,Option.any]
  | some a =>
    cases p : f.ledger.read a.signed <;>
      simp [Knowledge,e,acknowledges,← read_iff,p,Option.any,and_assoc]


def distinct (f : File) (t : Moment) :=
  (visible f.ledger.trail t).all fun x =>
    x.uid != f.request.uid && x.time != f.request.time

def Distinct (f : File) (t : Moment) :=
  ∀ x ∈ visible f.ledger.trail t, x.uid ≠ f.request.uid ∧ x.time ≠ f.request.time

theorem distinct_iff (f t) : distinct f t = true ↔ Distinct f t := by
  simp [distinct,Distinct,List.all_eq_true]

def notifiedHolder (f : File) (s : State) :=
  s.history.getLast? == some f.move &&
  priorDelivery f.ledger.box f.request.time f.move &&
  s.current.b.creditor == f.move.next && s.current.b.debtor == f.move.debtor &&
  s.current.b.key == f.move.key && s.current.b.deal == f.move.deal &&
  f.move.next != f.move.debtor

def Title (f : File) (s : State) :=
  s.history.getLast? = some f.move ∧
  (∃ l ∈ f.ledger.box.letters, Concerns f.ledger.box.view f.move l ∧
    ∃ d, l.reached = some d ∧ l.sent.through d = true ∧ d.earlier f.request.time = true) ∧
  s.current.b.creditor = f.move.next ∧ s.current.b.debtor = f.move.debtor ∧
  s.current.b.key = f.move.key ∧ s.current.b.deal = f.move.deal ∧
  f.move.next ≠ f.move.debtor

theorem title_iff (f s) : notifiedHolder f s = true ↔ Title f s := by
  simp only [notifiedHolder,Title,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    show priorDelivery = Fiction.priorLetter from rfl,Fiction.prior_iff,and_assoc]



def directed (f : File) (s : State) :=
  f.key == s.current.b.key && f.request.deal == s.current.b.deal &&
  s.current.b.conduct == .doAct && s.current.terms.due.through f.request.time &&
  s.current.b.matches {f.request.what with quantity := s.current.b.units}

def Address (f : File) (s : State) :=
  f.key = s.current.b.key ∧ f.request.deal = s.current.b.deal ∧
  s.current.b.conduct = .doAct ∧ s.current.terms.due.through f.request.time = true ∧
  Owes s.current.b f.request.what.against f.request.what.byWhom
    f.request.what.conduct f.request.what.object s.current.b.units

theorem directed_iff (f s) : directed f s = true ↔ Address f s := by
  simp only [directed,Address,Bool.and_eq_true,beq_iff_eq,Dogma.demand_iff,and_assoc]

def excess (f : File) (t : Moment) (s : State) : Option Nat :=
  if distinct f t && notifiedHolder f s && directed f s &&
     f.note.any (acknowledges f s) && f.term == .yes &&
     decide (s.current.b.units < f.request.what.quantity) &&
     decide (f.request.what.quantity ≤ f.ledger.initial.b.units)
  then some (f.request.what.quantity - s.current.b.units) else none


def Wrong (f : File) (t : Moment) (s : State) (n : Nat) :=
  Distinct f t ∧ Title f s ∧ Address f s ∧ Knowledge f s ∧ f.term = .yes ∧
  0 < n ∧ s.current.b.units + n = f.request.what.quantity ∧
  f.request.what.quantity ≤ f.ledger.initial.b.units

theorem excess_iff (f t s n) : excess f t s = some n ↔ Wrong f t s n := by
  simp only [excess,Defects.if_result,Option.some.injEq,Bool.and_eq_true,distinct_iff,
    title_iff,directed_iff,knowledge_iff,beq_iff_eq,decide_eq_true_eq,Wrong,and_assoc]
  repeat' apply and_congr_right; intro _
  omega

theorem boundary {f t s n} (h : Wrong f t s n) (r : Recorded f.ledger f.request.time s) :
    f.request.what.byWhom = f.move.next ∧ f.request.what.against = f.move.debtor ∧
    f.key = f.move.key ∧ f.request.deal = f.move.deal ∧
    s.current.b.units < f.request.what.quantity ∧
    0 < n ∧ n ≤ s.toHolder + s.toOthers ∧
    ∃ a, f.note = some a ∧ a.signer = f.move.next ∧ n ≤ a.credited := by
  obtain ⟨_,⟨_,_,cr,db,k,d,_⟩,⟨key,deal,_,_,toD,byC,_⟩,
    ⟨a,mem,who,_,_,_,credit,_⟩,_,pos,num,cap⟩ := h
  have account := (no_duplicate _ _ _ _ _ ((read_iff ..).mpr r)).1
  have actor := byC.symm.trans cr
  exact ⟨actor,toD.symm.trans db,key.trans k,deal.trans d,by omega,pos,by omega,
    a,mem,who.trans actor,by omega⟩

end Dogma.Cession.WrongfulDemand
