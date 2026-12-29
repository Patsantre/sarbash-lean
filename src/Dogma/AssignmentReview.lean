import Dogma.OffsetAssignmentTests
import Dogma.CessionConsent
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 22000
namespace Dogma.Offset.Triangle.ByAssignment.Current
open Cession



inductive Approach where
  | regular | moneySurvives
  deriving DecidableEq, Repr
inductive At where
  | received | sent
  deriving DecidableEq, Repr
structure Policy where
  scope : Scope := .contract
  approach : Approach := .regular
  clock : At := .received
  law : Cut.Reading := {}
  deriving Repr
structure CheckList where
  votes : Votes.Facts := {}
  ban : Bool := false
  short : Nat := 0
  deriving Repr, DecidableEq

def situation (c : CheckList) : Ban.Situation :=
  ⟨c.ban,false,c.short,⟨false,false⟩,none,⟨false,false⟩⟩

def correct (c : CheckList) (p : Price) (a : Bargain) (t : Moment) :=
  Votes.allowed (interim p) p.event.move t a c.votes (situation c)

def fit (m : Approach) (c : CheckList) (p : Price) (a : Bargain) (t : Moment) :=
  correct c p a t ||
  (m == .moneySurvives && Foreign.cashBond (interim p).b &&
    Votes.features (interim p) p.event.move a.quantity c.votes)

def Qualified (m : Approach) (c : CheckList) (p : Price) (a : Bargain) (t : Moment) :=
  correct c p a t = true ∨
  m = .moneySurvives ∧ Foreign.cashBond (interim p).b = true ∧
    Votes.Permitted (interim p) p.event.move a.quantity c.votes

theorem fit_iff (m c p a t) : fit m c p a t = true ↔ Qualified m c p a t := by
  simp [fit,Qualified,Votes.features_iff,and_assoc]

def check (m : Approach) (c : CheckList) (p : Price) (t : Moment) :=
  match p.event.cause with
  | .agreement a => fit m c p a t
  | _ => true

theorem check_iff (m c p t) : check m c p t = true ↔
    ∀ a, p.event.cause = .agreement a → Qualified m c p a t := by
  cases h : p.event.cause <;> simp [check,h,fit_iff]

inductive Refusal where
  | later | notConfirmed | otherBasis | requiresDecision | inconsistent
  deriving Repr, DecidableEq



def assess (v : Policy) (c : CheckList) (f : File) (t cut : Moment) :
    Except Refusal Share :=
  if t.through cut then
    if certain f.price.event cut && f.price.event.move.date.through t then
      if applies v.scope f then
        if check v.approach c f.price t then
          match acquire f.price cut with
          | some s => .ok s
          | none => .error .inconsistent
        else .error .requiresDecision
      else .error .otherBasis
    else .error .notConfirmed
  else .error .later

def Valid (v : Policy) (c : CheckList) (f : File) (t cut : Moment) (s : Share) :=
  t.through cut = true ∧ f.price.event.move.date.through t = true ∧
  ((∃ a, f.price.event.cause = .agreement a) ∨ v.scope = .analogous) ∧
  (∀ a, f.price.event.cause = .agreement a → Qualified v.approach c f.price a t) ∧
  Wire f.price ∧ Change (interim f.price) f.price.event cut f.price.permitted s

theorem assess_iff (v c f t cut s) :
    assess v c f t cut = .ok s ↔ Valid v c f t cut s := by
  have vc : ∀ x : Share, acquire f.price cut = some x → certain f.price.event cut = true := by
    intro x e
    obtain ⟨d,h,g,j⟩ := ((acquire_iff ..).mp e).2.1
    simp [certain,h,Option.any,g,j]
  unfold Valid
  rw [←applies_iff,←check_iff,←acquire_iff]
  cases k : acquire f.price cut with
  | none =>
    simp only [assess,k]
    repeat' first | split | simp
  | some x =>
    have z := vc x k
    simp only [assess,k,z,true_and,Bool.true_and,Option.some.injEq]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all

theorem noFuture (v c f t cut) (h : t.through cut = false) :
    assess v c f t cut = .error .later := by simp [assess,h]

theorem valid_iff (v c f t cut s) :
    assess v c f t cut = .ok s ↔ t.through cut = true ∧
    f.price.event.move.date.through t = true ∧ applies v.scope f = true ∧
    check v.approach c f.price t = true ∧ acquire f.price cut = some s := by
  rw [assess_iff,Valid,applies_iff,check_iff,acquire_iff]

end Dogma.Offset.Triangle.ByAssignment.Current
