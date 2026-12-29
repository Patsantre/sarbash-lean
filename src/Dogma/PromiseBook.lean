import Dogma.PromisePortfolio



set_option autoImplicit false
namespace Dogma.Personal.Promise.Portfolio
open Obligations.Surety (Receipt received)

structure Credit where
  deed : Instrument
  currency : Key
  before : Bool
  later : Bool
  signed : Moment
  cut : Moment
  complete : Evidence
  journal : List (Item (Receipt Key))

def prior (f : Credit) := f.journal.filter (fun x => x.time.through f.cut)
def events (f : Credit) := (prior f).map Item.what
def paid (f : Credit) := received (events f) f.cut.day (fun r => r.under=some f.deed.id)
def setup (f : Credit) : Cover :=
  ⟨f.deed,.series f.before f.later,[],[],f.signed,paid f⟩

def free (f : Credit) (n : Nat) := n-paid f
theorem previous (f n) (h : f.deed.totalPaymentLimit=some n) :
    f.deed.remainingLimit f.cut.day (events f)=some (free f n) := by
  simp [Obligations.Surety.Terms.remainingLimit,h,free,paid]

def proper (f : Credit) (x : DebtBalance) :=
  x.component==.principal && x.principal==x.file.debt && x.currency==f.currency &&
  decide (Basis x)

def blanket (f : Credit) :=
  match f.deed.scope with | .allExistingAndFuture => true | _ => false

def admitted (f : Credit) (n : Nat) (xs : List DebtBalance) :=
  f.complete==.yes && contract f.deed.formation && f.deed.business &&
  blanket f && f.deed.totalPaymentLimit==some n &&
  (f.before || f.later) && distinct f.deed.debtor f.deed.creditor f.deed.surety &&
  f.signed.through f.cut && decide (paid f≤n) && Trace.ordered (prior f) &&
  (prior f).all (fun r => r.time.day==r.what.day && decide (0<r.what.amount) &&
    (!(r.what.under==some f.deed.id) || (f.signed.through r.time &&
      decide (f.deed.effectiveFrom≤r.time.day) && f.deed.activeOn r.time.day)) ) &&
  Many.distinct (xs.map (fun x => x.principal.key)) && xs.all (proper f)

def line (f : Credit) (x : DebtBalance) :=
  if eligible (prepare (setup f) x f.cut) then x.due else 0

theorem covered (f x n) :
    line f x=n ↔ (Within (setup f) x f.cut ∧ x.due=n) ∨ (¬Within (setup f) x f.cut ∧ n=0) := by
  cases h : eligible (prepare (setup f) x f.cut) <;> simp [line,←within_iff,h,eq_comm]

def value (f : Credit) (n : Nat) (xs : List DebtBalance) :=
  if admitted f n xs then some (min (free f n) (total (xs.map (line f)))) else none

def submit (f : Credit) (n : Nat) (xs : List DebtBalance) (split : List Nat) :=
  admitted f n xs && check (free f n) (xs.map (line f)) split

theorem feasible (f n xs split) : submit f n xs split=true ↔
    admitted f n xs=true ∧ Maximal (n-paid f) (xs.map (line f)) split := by
  simp only [submit,Bool.and_eq_true,all,free]

theorem full (f n xs q) : value f n xs=some q ↔
    ∃ split, submit f n xs split=true ∧ total split=q := by
  unfold value
  cases h : admitted f n xs
  · simp [submit,h]
  simp only [if_true,Option.some.injEq]
  constructor
  · intro a
    exact ⟨_,(Bool.and_eq_true ..).mpr ⟨h,live ..⟩,(attain ..).2.trans a⟩
  rintro ⟨split,u,rfl⟩
  exact ((beq_iff_eq ..).mp (Bool.and_eq_true .. |>.mp ((Bool.and_eq_true ..).mp u).2).2).symm

theorem oneLimit (f n xs split) (h : submit f n xs split=true) :
    f.deed.totalPaymentLimit=some n ∧
    Many.Distinct (xs.map (fun x => x.principal.key)) ∧
    paid f+total split≤n ∧ (total split<total (xs.map (line f)) → paid f+total split=n) := by
  obtain ⟨u,g⟩ := (Bool.and_eq_true ..).mp h
  simp only [admitted,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,decide_eq_true_eq,and_assoc] at u
  obtain ⟨_,_,_,_,c,_,_,_,le,_,_,d,_⟩ := u
  simp only [check,Bool.and_eq_true,beq_iff_eq,free] at g
  exact ⟨c,d,by omega,by omega⟩

theorem bothDebts (f n x y a b u v) (h : admitted f n [x,y]=true)
    (p : recover (setup f) x f.cut=some u) (q : recover (setup f) y f.cut=some v) :
    submit f n [x,y] [a,b]=true ↔ (a,b) ∈ allocate (setup f) x y f.cut := by
  have j : line f x=x.due := (covered ..).mpr (Or.inl ⟨((recover_iff ..).mp p).1,rfl⟩)
  have k : line f y=y.due := (covered ..).mpr (Or.inl ⟨((recover_iff ..).mp q).1,rfl⟩)
  simp only [submit,h,Bool.true_and,List.map,j,k]
  simp only [admitted,Bool.and_eq_true,beq_iff_eq,and_assoc,
    List.map,Many.distinct,decide_eq_true_eq,List.all_cons,proper] at h
  obtain ⟨_,_,_,_,c,_,_,_,_,_,_,dx,_,_,_,_,s,_,_,_,t,_⟩ := h
  exact both (setup f) x y f.cut a b n u v c (by simpa using dx) (s.trans t.symm) p q
end Dogma.Personal.Promise.Portfolio
