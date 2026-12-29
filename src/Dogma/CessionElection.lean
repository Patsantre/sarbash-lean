import Dogma.ElectionCases
import Dogma.CessionSource



set_option autoImplicit false
namespace Dogma.Alternative.Transfer

structure File where
  c : Case
  move : Cession.Move
  agreement : Cession.Bargain
  terms : Replacement.Attributes
  permitted : Bool
  deriving Repr, DecidableEq

def next (f : File) := {f.c with k:=f.move.next}
def original (f : File) (w : Act) : Cession.Right := ⟨owes f.c w,.ordinary,f.terms⟩
def source (f : File) : Cession.Event := ⟨f.move,.agreement f.agreement,some f.move.date⟩

def passes (f : File) (w : Act) :=
  w.units == f.agreement.quantity &&
    (Cession.change (original f w) (source f) f.move.date f.permitted).any
      (fun s => s.prior.b.units == 0 && s.acquired.b == owes (next f) w)

theorem complete (f w) : passes f w=true ↔ w.units=f.agreement.quantity ∧
    ∃ s, Cession.Change (original f w) (source f) f.move.date f.permitted s ∧
      s.prior.b.units=0 ∧ s.acquired.b=owes (next f) w := by
  cases h : Cession.change (original f w) (source f) f.move.date f.permitted <;>
    simp [passes,←Cession.change_iff,h,Option.any]

def prior (f : File) (xs : List Event) := xs.filter fun x => x.time.earlier f.move.date
def later (f : File) (xs : List Event) := xs.filter fun x => f.move.date.earlier x.time



def disputed (f : File) (x : Event) :=
  if x.deal≠f.c.deal ∨ x.what.debt≠f.c.debt then false
  else match x.what.way with
  | .written l =>
    l.sent.through f.move.date && !l.arrival.any (fun d => d.earlier f.move.date)
  | .conduct d => f.move.date.earlier x.time && d.recipient==f.c.k
  | .oral _ _ => false

inductive Answer where
  | orderOpen | separateInquiry | satisfiedBefore | afterTransfer (a : Ask)
  deriving Repr, DecidableEq

def clean (f : File) (t : Moment) (xs : List Event) :=
  f.move.date.through t && (next f).suitable && Trace.ordered xs &&
    xs.all (fun x => x.uid != f.move.id && coherent x && x.time.through t)

def pending (f : File) (xs : List Event) :=
  xs.any (fun x => x.deal == f.c.deal && x.what.debt == f.c.debt && x.time == f.move.date)


def retained (f : File) (t : Moment) (xs : List Event) (x : Event) :=
  if xs.any (satisfies f.c x f.move.date) then some Answer.satisfiedBefore
  else if !passes f x.what.act then none
  else if (later f xs).any (satisfies (next f) x t) then some (.afterTransfer .discharged)
  else some (.afterTransfer (.claim (owes (next f) x.what.act)))

def review (v : View) (f : File) (t : Moment) (xs : List Event) : Option Answer :=
  if !clean f t xs then none
  else if pending f xs then some .orderOpen
  else if xs.any (disputed f) then some .separateInquiry
  else match state v f.c f.move.date (prior f xs) with
  | none => none
  | some (.fixed x) => retained f t xs x
  | some (.free _) =>
    if f.c.acts.all (passes f) then
      (result v (next f) t (later f xs)).map Answer.afterTransfer
    else none

def Ready (f : File) (t : Moment) (xs : List Event) :=
  clean f t xs=true ∧ pending f xs=false ∧ xs.any (disputed f)=false

theorem fixed (v f t xs x) (g : Ready f t xs)
    (q : Well f.c f.move.date (prior f xs)) (d : Decisive v f.c f.move.date (prior f xs) x) :
    review v f t xs=retained f t xs x := by
  simp [review,g.1,g.2.1,g.2.2,(fixed_iff ..).mpr ⟨q,d⟩]

theorem binding (v f t xs x a) (g : Ready f t xs)
    (q : Well f.c f.move.date (prior f xs)) (d : Decisive v f.c f.move.date (prior f xs) x) :
    review v f t xs=some (.afterTransfer a) ↔
    (¬ ∃ e ∈ xs, Performed f.c x f.move.date e) ∧ passes f x.what.act=true ∧
    ((a=.discharged ∧ ∃ e ∈ later f xs, Performed (next f) x t e) ∨
     (a=.claim (owes (next f) x.what.act) ∧ ¬ ∃ e ∈ later f xs, Performed (next f) x t e)) := by
  rw [fixed _ _ _ _ _ g q d]
  have u (c : Case) (t : Moment) (ys : List Event) :
      ys.any (satisfies c x t)=true ↔ ∃ e ∈ ys, Performed c x t e := by
    simp [List.any_eq_true,satisfies_iff]
  rw [←u,←u]
  cases k : xs.any (satisfies f.c x f.move.date) <;>
    cases j : passes f x.what.act <;> cases h : (later f xs).any (satisfies (next f) x t) <;>
    simp [retained,k,j,h,eq_comm]

theorem stays (v f t xs x b) (g : Ready f t xs)
    (atFirst : state v f.c f.move.date (prior f xs)=some (.fixed x))
    (after : review v f t xs=some (.afterTransfer (.claim b))) :
    Cession.Content (owes f.c x.what.act) b ∧ b.creditor=f.move.next ∧ b.debtor=f.c.d ∧
      b=owes (next f) x.what.act ∧ passes f x.what.act=true := by
  obtain ⟨q,d⟩ := (fixed_iff ..).mp atFirst
  obtain ⟨_,ok,h⟩ := (binding _ _ _ _ _ _ g q d).mp after
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · contradiction
  cases h
  have k := (Cession.replace_iff (owes f.c x.what.act) (owes (next f) x.what.act)
    .creditor f.move.next).mp rfl
  exact ⟨k.1,rfl,rfl,rfl,ok⟩

theorem unselected (v f t xs who) (g : Ready f t xs)
    (st : state v f.c f.move.date (prior f xs)=some (.free who))
    (all : ∀ w ∈ f.c.acts, passes f w=true) :
    review v f t xs=(result v (next f) t (later f xs)).map Answer.afterTransfer := by
  have h : f.c.acts.all (passes f)=true := (List.all_eq_true ..).mpr all
  simp [review,g.1,g.2.1,g.2.2,st,h]
end Dogma.Alternative.Transfer
