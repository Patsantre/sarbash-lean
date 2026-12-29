import Dogma.OrderWork
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Redress.Actors.Work
open Actor
def work : Object → Bool
  | .work _ => true
  | _ => false

def present (x : Job) := work x.frame.principal.object &&
  x.frame.proposal.time==x.due && x.due.through x.asOf &&
  x.frame.proposal.what.units==x.frame.principal.units && x.frame.intact && x.frame.same &&
  x.frame.principal.debtor != x.frame.principal.creditor

structure Result where
  commissioned : Bool
  mustTake : Bool
  assessment : Decision
  owed : Option Bond
  deriving Repr, DecidableEq

def examine (x : Job) (v : Defects.Reading) (a : Dossier) (l : Loss) (p : Person) :=
  if present x then some (Result.mk (given x) (compelled x) (decideCase x v) (recover x v a l p))
  else none

theorem visible (x) : present x=true ↔
    (∃ k, x.frame.principal.object=.work k) ∧
    x.frame.proposal.time=x.due ∧ x.due.through x.asOf=true ∧
    x.frame.proposal.what.units=x.frame.principal.units ∧ x.frame.intact=true ∧ Same x.frame ∧
    x.frame.principal.debtor≠x.frame.principal.creditor := by
  have w (o : Object) : work o=true ↔ ∃ k, o=.work k := by cases o <;> simp [work]
  simp [present,w,same_iff,and_assoc]

theorem separates (x v a l p r) (h : examine x v a l p=some r) :
    (r.commissioned=true ↔ Commissioned x.frame ∧ Outsider x.frame) ∧
    (r.mustTake=true ↔ r.commissioned=true ∧ x.defect=false ∧ x.personal=[]) ∧
    (∀ b, r.owed=some b → r.mustTake=false ∧ b.debtor=p ∧ b.units=l.units ∧
      r.commissioned=true ∧ x.delivered=true ∧ x.defect=true ∧
      a.act=.transfer x.frame.proposal ∧ a.file.breach.debt.debtor=p) := by
  obtain ⟨ok,w⟩ := (Defects.if_result ..).mp h
  have eq := Option.some.inj w
  subst r
  obtain ⟨_,_,_,size,_,same,distinct⟩ := (visible ..).mp ok
  refine ⟨by simpa [distinct] using order x,?_,?_⟩
  · change compelled x=true ↔ given x=true ∧ _
    rw [take _ size,order]
    simp [same,and_assoc]
  · intro b ha
    obtain ⟨f,_,k,d,_,u,_,m⟩ := dossier _ _ _ _ _ _ ha
    obtain ⟨s,⟨g,⟨e,i,_⟩,_⟩,_⟩ := (recover_iff ..).mp ha
    exact ⟨m,d,u,g,e,i,f,k⟩

theorem once (x v a f l p q b d)
    (h : recover x v a l p=some b) (j : recover x v f l q=some d) :
    p=q ∧ b=d := by
  obtain ⟨s,k,_,u⟩ := (recover_iff ..).mp h
  obtain ⟨t,m,_,w⟩ := (recover_iff ..).mp j
  have eq := Decision.heard.inj (((heard ..).mpr k).symm.trans ((heard ..).mpr m))
  subst t
  exact uniqueParty _ _ _ _ _ _ _ _ _ u w

namespace Tests
open Dated (proof harm swap)
def base : Job :=
  ⟨Defects.work.frame,[],true,true,Defects.work.frame.proposal.time,Defects.work.asOf,.no⟩
def offer := {base with defect:=false,delivered:=false}
def run (x : Job) (p := 10) (v := Defects.Reading.context) (c := Defects.work) (who := p) :=
  (examine x v (proof c (.quality v) who) (harm c) p).map fun u =>
    (u.commissioned,u.mustTake,u.assessment,u.owed.map Bond.units)

theorem forms :
    run offer=some (true,true,.outside,none) ∧
    run {offer with delivered:=true}=some (true,true,.outside,none) ∧
    run {offer with personal:=[.essence]}=some (true,false,.outside,none) ∧
    run {offer with personal:=[.contract]}=some (true,false,.outside,none) ∧
    run {offer with defect:=true}=some (true,false,.outside,none) ∧
    run {offer with frame:={offer.frame with directions:=[]}}=some (false,false,.outside,none) ∧
    run {offer with frame:={offer.frame with jobs:=[Actor.staff]}}=some (false,false,.outside,none) ∧
    run {base with due:=⟨6,2⟩}=none ∧ run {base with asOf:=⟨6,0⟩}=none ∧
    run {base with frame:=Actor.Trials.lost.frame}=none ∧
    run {base with frame:=Actor.Trials.doubled.frame}=none := by
  repeat' first | apply And.intro | rfl
theorem parties :
    run base=some (true,false,.heard (some false),some 40) ∧
    run base 30=some (true,false,.heard (some false),none) ∧
    run base 30 .literal=some (true,false,.heard (some false),some 40) ∧
    run base 10 .literal=some (true,false,.heard (some false),none) ∧
    run {base with law:=.yes}=some (true,false,.heard (some true),none) ∧
    run {base with law:=.yes} 30=some (true,false,.heard (some true),some 40) ∧
    run {base with law:=.yes} 30 .context Defects.work 10=some (true,false,.heard (some true),none) ∧
    run {base with law:=.unknown} 10=some (true,false,.unknown,none) ∧
    run {base with law:=.unknown} 30=some (true,false,.unknown,none) ∧
    run {base with law:=.unknown} 30 .literal=some (true,false,.heard none,some 40) ∧
    run {base with law:=.conflict} 30 .literal=some (true,false,.conflict,none) ∧
    run base 10 .context (swap 9 30)=some (true,false,.heard (some false),none) ∧
    run base 10 .context (swap 8 31)=some (true,false,.heard (some false),none) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Actors.Work
