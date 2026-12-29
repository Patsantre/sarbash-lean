import Dogma.MeansSpectrum
import Dogma.MeansQuotaProof
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

structure View where
  law : Rule := {}
  quota : Quota.Policy := .perNotice
  repeatRule : Repeat := .once
  treatment : Means.Reading := .uncovered
  deriving Repr, DecidableEq

structure Choice where
  path : World
  accessNow : Bool
  deriving Repr, DecidableEq

def choices (a : Docket) :=
  (worlds a.facts).bind fun w => a.bank.order.permit.options.map (Choice.mk w)

def Known (a : Docket) (c : Choice) :=
  Fits a.facts c.path ∧ a.bank.order.permit.allows c.accessNow=true

theorem choices_iff (a : Docket) (c : Choice) : c ∈ choices a ↔ Known a c := by
  cases c
  simp [choices,Known,Joint.collect,List.mem_map,Evidence.option_iff,worlds_iff]

structure Accounted where
  principalLeft : Nat
  oppositeLeft : Nat
  cash : Nat
  net : Nat
  deriving Repr, DecidableEq

def observed (d : Facts) (s : Register.Ledger) : Accounted :=
  ⟨Register.room s d.principal,Register.room s d.opposite,
   s.money d.principal.b.key,s.offset d.principal.b.key⟩

structure Result where
  booked : Accounted
  refusedOrLate : Nat
  refusedLeft : Range
  canOffset : Nat
  canDebit : Nat
  maySeek : Form
  deriving Repr, DecidableEq

def report (v : View) (a : Docket) (t : Moment) (n : Nat) (c : Choice)
    (s : Register.Ledger) : Result :=
  let f := a.facts
  let b := f.principal.b
  let u := Register.used s b.key
  let offset := Quota.availableNow v.quota v.repeatRule v.law f t s c.path
  let direct := debit b a.bank t c.path.owns c.accessNow (Register.room s f.principal)
  ⟨observed f s,n,unpaid b.units n u,offset,direct,
    amounts v.treatment b.units n u offset direct a.relation.bound⟩

inductive Opinion where
  | journalGap
  | absent (actual : Accounted)
  | found (answer : Result)
  deriving Repr, DecidableEq

def opinion (v : View) (a : Docket) (t : Moment) (n : Nat) (c : Choice) : Opinion :=
  match Quota.account v.quota v.law a t c.path with
  | none => .journalGap
  | some s => if c.path.owns then .found (report v a t n c s) else .absent (observed a.facts s)



def consult (v : View) (a : Docket) (t : Moment) : Option (List (Choice × Opinion)) :=
  (hear a t).map fun n => (choices a).map fun c => (c,opinion v a t n c)

theorem consult_iff (v : View) (a : Docket) (t : Moment) (rows : List (Choice × Opinion)) :
    consult v a t = some rows ↔
      ∃ n, HearingAt a t n ∧ (choices a).map (fun c => (c,opinion v a t n c))=rows := by
  simp [consult,Option.map_eq_some',hear_iff]

theorem opinion_iff (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (o : Opinion) :
    (c,o) ∈ rows ↔ Known a c ∧ ∃ n, HearingAt a t n ∧ opinion v a t n c=o := by
  obtain ⟨n,h,rfl⟩ := (consult_iff ..).mp ok
  have single (m : Nat) : HearingAt a t m ↔ n=m := by
    rw [←hear_iff,(hear_iff ..).mpr h,Option.some.injEq]
  simp [List.mem_map,choices_iff,single]
  constructor
  · rintro ⟨x,k,rfl,q⟩;exact ⟨k,q⟩
  · rintro ⟨k,q⟩;exact ⟨_,k,rfl,q⟩

theorem found_iff (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) :
    (c,.found r) ∈ rows ↔ Known a c ∧ c.path.owns=true ∧
      ∃ n s, HearingAt a t n ∧ Quota.account v.quota v.law a t c.path=some s ∧ report v a t n c s=r := by
  rw [opinion_iff _ _ _ _ ok]
  cases j : Quota.account v.quota v.law a t c.path <;> cases f : c.path.owns <;>
    simp [opinion,j,f]

theorem noRight (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (known : a.facts.right=.no) :
    (c,.found r) ∉ rows := by
  intro h
  obtain ⟨k,own,_⟩ := (found_iff _ _ _ _ ok _ _).mp h
  have e := k.1.1
  simp [known,own,Evidence.allows] at e

theorem eligible (a : Docket) (t : Moment) (n : Nat) (h : HearingAt a t n) :
    n ≤ a.facts.principal.b.units ∧ a.facts.opposite.b.key≠a.facts.principal.b.key := by
  obtain ⟨u,_,e,f,_,_,_,_,_,_,g,b,r,k⟩ := h
  rw [e] at f ⊢
  exact ⟨Secondary.bounded .citation .receipt _ u t (some (visibleHistory a.history t)) _
    ((prelim_iff ..).mpr (Or.inr ⟨visibleHistory a.history t,rfl,g,b,r,k⟩)),f⟩
end Dogma.Secondary.Means.Instant
