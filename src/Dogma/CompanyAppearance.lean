import Dogma.CompanyExample
set_option autoImplicit false
namespace Dogma.Verification.Company.Appearance



inductive Review where
  | other | missingSignature | expired | identify | mayWait | noGroundHere
  deriving Repr, DecidableEq

def assess (g : Grant) (p : Presentation) (t : Moment) (xs : List Notice) :=
  if !ordinary g p || !p.time.through t then Review.other
  else if !p.managerSigned then .missingSignature
  else if !currentFace g t then .expired
  else if !personKnown p then .identify
  else if wait g p t xs then .mayWait else .noGroundHere

theorem protectedHere (g p t xs) :
    assess g p t xs = .mayWait ↔ Scope g p ∧ p.managerSigned = true ∧
      Waiting p t (relevant g xs) ∧ p.ready = true ∧ currentFace g t=true := by
  rw [←wait_iff]
  by_cases w : wait g p t xs=true
  · obtain ⟨a,b,c,_,j⟩ := (wait_iff ..).mp w
    simp [assess,w,j,(ordinary_iff ..).mpr a,b,c.2.2.1,personKnown,c.1,c.2.1]
  simp [assess,w]; repeat' first | split | simp_all

theorem unsigned (g : Grant) (p : Presentation) (h : p.managerSigned=false)
    (t : Moment) (xs : List Notice) (sig : Bool) :
    wait g p t xs=false ∧ issued g p sig=false ∧ active g p t sig=false := by
  simp [wait,ordinaryWriting,active,issued,h]

open Trials
def check (p : Presentation) (xs : List Notice := []) :=
  (special p paid.time (relevant grant xs),assess grant p paid.time xs,heard p grant paid xs)

theorem onePayment :
    check {real with managerSigned:=false} = (true,.missingSignature,.cases false [weak]) ∧
    check real = (true,.mayWait,.cases true [ok]) ∧
    check patent = (true,.mayWait,.cases true [bad]) ∧
    check paper = (true,.mayWait,.cases true [bad,ok]) ∧
    check real [numbered 42] = (false,.noGroundHere,.cases false [ok]) ∧
    check {real with handedByPrincipal:=true} = (false,.noGroundHere,.cases false [ok]) ∧
    check {real with ready:=false} = (true,.noGroundHere,.cases false [ok]) ∧
    assess grant {real with identified:=false} paid.time [] = .identify := by
  repeat' first | apply And.intro | rfl
theorem visible (g p t xs) (h : assess g p t xs=.mayWait) (v : g.endVisible=true)
    (u) (e : g.expires=some u) : t.earlier u=true :=
  (currentFace_iff ..).mp ((protectedHere ..).mp h).2.2.2.2 v u e

def ends (d : Moment) (shown := true) := {grant with expires:=some d,endVisible:=shown}
theorem timeLimit :
    assess (ends ⟨4,1⟩) real real.time []=.expired ∧
    heard real (ends ⟨4,1⟩)=.cases false [weak] ∧
    assess (ends paid.time) real real.time []=.mayWait ∧
    assess (ends paid.time) real paid.time []=.expired ∧
    heard real (ends paid.time)=.cases false [weak] ∧
    heard real (ends paid.time false)=.cases true [weak] ∧
    heard real (ends ⟨6,2⟩)=.cases true [ok] ∧
    active (ends paid.time false) real paid.time true=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Verification.Company.Appearance
