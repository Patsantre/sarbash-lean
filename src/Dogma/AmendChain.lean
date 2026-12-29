import Dogma.SuretyLimits
import Dogma.SuretyCeiling
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Personal.Amend.Chain
structure Parties where
  loan : Key
  security : Key
  debtor : Person
  creditor : Person
  surety : Person
  deriving DecidableEq, Repr

structure File where
  link : Parties
  opened : Nat
  first : Terms
  advance : Advance
  cut : Nat
  known : Nat

structure Approval where
  link : Parties
  item : Specific
  exact : Terms
  clear : Evidence

structure Edit where
  link : Parties
  proposal : Change
  consents : List Approval

def initial (f : File) :=
  f.link.loan != f.link.security && f.link.debtor != f.link.creditor &&
  f.link.debtor != f.link.surety && f.link.creditor != f.link.surety &&
  decide (f.opened≤f.cut ∧ f.opened≤f.first.date ∧ 0<f.first.amount)

def document (f : File) (x : Edit) (w : Approval) :=
  w.link==f.link && w.item.key==x.proposal.key && w.exact==x.proposal.terms &&
  w.clear==.yes && decide (f.opened≤w.item.received ∧ f.opened≤w.item.coversFrom)
def letters (_f : File) (x : Edit) := x.consents.map Approval.item
def regular (f : File) (n : Nat) (x : Edit) :=
  x.link==f.link && decide (n<x.proposal.day ∧ x.proposal.day≤f.cut ∧
    x.proposal.day≤x.proposal.terms.date ∧ 0<x.proposal.terms.amount) &&
  x.consents.all (document f x)

theorem exactConsent (f n x) (h : regular f n x=true) :
    assents x.proposal f.cut f.known (letters f x)=true ↔
    ∃ w∈x.consents, w.link=f.link ∧ w.item.key=x.proposal.key ∧ w.exact=x.proposal.terms ∧
      w.clear=.yes ∧ w.item.received≤f.known ∧ w.item.coversFrom≤f.cut := by
  simp only [regular,document,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,and_assoc] at h
  rw [specific_iff]
  constructor
  · rintro ⟨s,m,_,r,d⟩
    obtain ⟨w,y,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,k,t,b,_⟩ := h.2.2 w y
    exact ⟨w,y,l,k,t,b,r,d⟩
  rintro ⟨w,k,_,y,_,_,a,b⟩
  exact ⟨_,List.mem_map.mpr ⟨w,k,rfl⟩,y,a,b⟩

abbrev State := Terms × Terms
def step (v : Scope) (f : File) (s : State) (x : Edit) :=
  terms v s.2 x.proposal f.advance (letters f x) f.cut f.known

def walk (v : Scope) (f : File) : Nat → State → List Edit → Option State
  | _,s,[] => some s
  | n,s,x::xs => if regular f n x then walk v f x.proposal.day (step v f s x) xs else none

inductive History (v : Scope) (f : File) : Nat → State → List Edit → State → Prop
  | start (n s) : History v f n s [] s
  | add {n x xs t} {s z : State} : regular f n x=true →
      z.1=x.proposal.terms ∧
      ((assents x.proposal f.cut f.known (letters f x)=true ∨ Safe s.2 x.proposal f.advance) ∧
        z.2=x.proposal.terms ∨
       ¬(assents x.proposal f.cut f.known (letters f x)=true ∨ Safe s.2 x.proposal f.advance) ∧
        z.2=limited v s.2 x.proposal f.advance) →
      History v f x.proposal.day z xs t → History v f n s (x::xs) t

theorem changed (v f n s x z) (h : regular f n x=true) :
    step v f s x=z ↔
      z.1=x.proposal.terms ∧
      ((assents x.proposal f.cut f.known (letters f x)=true ∨ Safe s.2 x.proposal f.advance) ∧
        z.2=x.proposal.terms ∨
       ¬(assents x.proposal f.cut f.known (letters f x)=true ∨ Safe s.2 x.proposal f.advance) ∧
        z.2=limited v s.2 x.proposal f.advance) := by
  have le := (of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).2).2.1
  cases z
  simp only [step,terms,Nat.not_lt.mpr le,if_false,Bool.or_eq_true,scope_iff]
  split <;> rename_i u <;> simp only [Bool.or_eq_true,scope_iff] at u
  all_goals
    simp only [u,Prod.mk.injEq,true_and,false_and,not_true_eq_false,or_false,not_false_eq_true,false_or]
    exact and_congr eq_comm eq_comm

theorem chain (v f n s xs t) : walk v f n s xs=some t ↔ History v f n s xs t := by
  constructor
  · induction xs generalizing n s with
    | nil => simp only [walk,Option.some.injEq];rintro rfl;exact .start _ _
    | cons x xs ih =>
      rw [walk]; split
      · rename_i h;intro ok
        exact .add h ((changed _ _ _ _ _ _ h).mp rfl) (ih _ _ ok)
      intro e;cases e
  intro a
  induction a with
  | start => rfl
  | add h k _ ih => rw [walk,h,if_pos rfl,(changed _ _ _ _ _ _ h).mpr k];exact ih

def run (v : Scope) (f : File) (xs : List Edit) :=
  if initial f && EventKeys.distinct (xs.map fun x => x.proposal.key)
  then walk v f f.opened (f.first,f.first) xs else none

theorem admitted (v f xs t) :
    run v f xs=some t ↔ initial f=true ∧ EventKeys.Unique (xs.map fun x => x.proposal.key) ∧
      History v f f.opened (f.first,f.first) xs t := by
  simp only [run,←EventKeys.distinct_iff,←chain]
  cases initial f <;> cases EventKeys.distinct (xs.map fun x => x.proposal.key) <;> simp

end Dogma.Personal.Amend.Chain
