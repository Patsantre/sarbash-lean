import Dogma.DefenceGoods



set_option autoImplicit false
namespace Dogma.Plural.Defence.Pleading

structure Claim where
  file : File
  holder : Person
  defendant : Person
  requested : Nat
  deriving Repr, DecidableEq
abbrev Suit := Item Claim

inductive Basis where
  | immature (date : Moment)
  | condition (occurred : Evidence)
  | invalid (proof : Evidence)
  | deception (allegedVictim : Person) (proof : Evidence)
  | additional (key : Key) (proof : Evidence)
  deriving Repr, DecidableEq

structure Source where
  file : File
  holder : Person
  relation : Scope
  fact : Basis
  deriving Repr, DecidableEq

structure Submission where
  suit : Suit
  author : Person
  source : Source
  form : Form
  deriving Repr, DecidableEq

abbrev Reply := Item Submission

def appropriate (s : Suit) (r : Reply) (t : Moment) :=
  let a := s.what
  let d := r.what
  wellFormed a.file && external a.file a.defendant a.holder &&
    s.deal==a.file.deal && 0<a.requested &&
    r.uid != s.uid && r.deal==s.deal && d.suit==s &&
    d.author==a.defendant && d.source.file==a.file && d.source.holder==a.holder &&
    s.time.earlier r.time && r.time.through t

theorem reference (s r t) :
    appropriate s r t=true ↔
    Frame s.what.file ∧ s.what.defendant∈s.what.file.group.payers.ids ∧
    s.what.holder∈s.what.file.group.holders.ids ∧ s.deal=s.what.file.deal ∧
    0<s.what.requested ∧ r.uid≠s.uid ∧ r.deal=s.deal ∧ r.what.suit=s ∧
    r.what.author=s.what.defendant ∧ r.what.source.file=s.what.file ∧
    r.what.source.holder=s.what.holder ∧ s.time.earlier r.time=true ∧
    r.time.through t=true := by
  simp [appropriate,frame_iff,endpoints,and_assoc]

def personal (p : Person) : Basis → Bool
  | .deception who _ => who==p
  | _ => true

def invocable (p : Person) (s : Source) :=
  participant p s.relation && personal p s.fact

def proofAt (m : Moment) : Basis → Evidence
  | .immature due => if m.earlier due then .yes else .no
  | .condition w => match w with
    | .yes => .no
    | .no => .yes
    | u => u
  | .deception _ w | .invalid w | .additional _ w => w

inductive Conclusion where
  | excluded
  | evaluate (state : Evidence)
  deriving Repr, DecidableEq

def check (s : Suit) (r : Reply) (t : Moment) : Option Conclusion :=
  if appropriate s r t then
    if invocable r.what.author r.what.source then
      some (.evaluate (proofAt s.time r.what.source.fact))
    else some .excluded
  else none

theorem belongsTo (p s) :
    invocable p s=true ↔
      (s.relation=.shared ∨ ∃ ps,s.relation=.parties ps ∧ p∈ps) ∧
      (∀ v e, s.fact=.deception v e → v=p) := by
  cases u : s.relation <;> cases w : s.fact <;> simp [invocable,u,w,participant,personal]

theorem judgment (s r t c) : check s r t=some c ↔
    appropriate s r t=true ∧
    ((invocable r.what.author r.what.source=true ∧
      c=.evaluate (proofAt s.time r.what.source.fact)) ∨
     (invocable r.what.author r.what.source=false ∧ c=.excluded)) := by
  cases h : appropriate s r t <;> cases k : invocable r.what.author r.what.source <;>
    simp [check,h,k,eq_comm]

theorem unrelated {s r t v e}
    (g : appropriate s r t=true) (z : r.what.source.fact=.deception v e)
    (other : v≠s.what.defendant) :
    check s r t=some .excluded := by
  have k := ((reference ..).mp g).2.2.2.2.2.2.2.2.1
  simp [check,g,invocable,personal,z,k,other]

theorem form (s r t m) :
    check s {r with what:={r.what with form:=m}} t=check s r t := by rfl

theorem anyPoint {s r t} (g : appropriate s r t=true)
    (j : participant r.what.author r.what.source.relation=true)
    (z : personal r.what.author r.what.source.fact=true) :
    check s r t=some (.evaluate (proofAt s.time r.what.source.fact)) := by
  simp [check,g,invocable,j,z]

theorem general {s r t i e} (g : appropriate s r t=true)
    (j : participant r.what.author r.what.source.relation=true)
    (z : r.what.source.fact=.additional i e) :
    check s r t=some (.evaluate e) := by
  simp [check,g,invocable,j,personal,z,proofAt]

theorem common {s r t} (g : appropriate s r t=true)
    (a : r.what.source.relation=.shared)
    (z : ∀ p e, r.what.source.fact≠.deception p e) :
    check s r t=some (.evaluate (proofAt s.time r.what.source.fact)) := by
  apply anyPoint g (by simp [participant,a])
  cases w : r.what.source.fact <;> try rfl
  exact False.elim (z _ _ w)
end Dogma.Plural.Defence.Pleading
