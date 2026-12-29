import Dogma.FaultGround



set_option autoImplicit false
namespace Dogma.Redress.Fault.Protection

def secured (a : File) (t : Moment) (l : Loss) :=
  if relevant a.breach t l && l.id != a.breach.debt.key then
    match liable (resolve .business .text a t) with
    | .no => some 0
    | .yes => (award .business .text a t l).map Bond.units
    | _ => none
  else none

theorem balance (a t l) (h : Interest a.breach t l) (ne : l.id≠a.breach.debt.key) :
    secured a t l=match liable (resolve .business .text a t) with
      | .yes => some l.units
      | .no => some 0
      | _ => none := by
  cases k : liable (resolve .business .text a t) <;>
    simp [secured,award,k,consequence,(relevant_iff ..).mpr h,ne,newDuty]

structure Accident (a : File) (t : Moment) (l : Loss) : Prop where
  correct : Ground.Record .text a t
  general : a.facts.basis=.general
  notKept : storage a.facts a.breach.event=false
  safe : Ground.effort a t=.yes
  innocent : Ground.observed a t=none
  closed : locked a.close t=true
  linked : Interest a.breach t l
  independent : l.id≠a.breach.debt.key

theorem contrast (a t l) (p : Accident a t l) :
    secured a t l=some (if a.facts.inBusiness && !Ground.prevented .text a t then l.units else 0) := by
  rw [balance _ _ _ p.linked p.independent,Ground.result _ _ _ _ p.correct]
  cases k : a.facts.inBusiness <;> cases s : Ground.prevented .text a t <;>
    simp [standard,p.general,p.notKept,k,p.safe,p.innocent,p.closed,s,responsibility,liable]



def sufficient (offered : Bool) (minimum : Nat) (a : File) (t : Moment) (l : Loss) :=
  if offered then (secured a t l).map fun n => decide (minimum≤n) else some false

theorem threshold (a t l) (p : Accident a t l) (o m) :
    sufficient o m a t l=some true ↔ o=true ∧
      (m=0 ∨ a.facts.inBusiness=true ∧ Ground.prevented .text a t=false ∧ m≤l.units) := by
  unfold sufficient
  rw [contrast _ _ _ p]
  cases o <;> cases a.facts.inBusiness <;> cases Ground.prevented .text a t <;>
    simp <;> omega

theorem extra (a b t l) (p : Accident a t l) (q : Accident b t l)
    (biz : a.facts.inBusiness=true) (private_ : b.facts.inBusiness=false)
    (o m) :
    (sufficient o m a t l=some true ∧ sufficient o m b t l=some false) ↔
      o=true ∧ 0<m ∧ m≤l.units ∧ Ground.prevented .text a t=false := by
  rw [threshold _ _ _ p]
  simp only [sufficient,contrast _ _ _ q,private_,biz]
  cases o <;> cases Ground.prevented .text a t <;> simp <;> omega

def status (a : File) (biz : Bool) := {a with facts:={a.facts with inBusiness:=biz}}

theorem sameHistory (a t l) (p : Accident a t l) (biz) :
    Accident (status a biz) t l :=
  ⟨⟨p.correct.valid,p.correct.act,p.correct.wrong,p.correct.obstacles⟩,p.general,
    p.notKept,p.safe,p.innocent,p.closed,p.linked,p.independent⟩

theorem changeOnlyBusiness (a t l) (p : Accident a t l) (o m) :
    (sufficient o m (status a true) t l=some true ∧
     sufficient o m (status a false) t l=some false) ↔
      o=true ∧ 0<m ∧ m≤l.units ∧ Ground.prevented .text a t=false :=
  extra _ _ _ _ (sameHistory _ _ _ p true) (sameHistory _ _ _ p false) rfl rfl _ _

theorem noAutomaticChoice (a t l) (p : Accident a t l) (m) (outside : l.units<m) :
    sufficient true m a t l=some false := by
  unfold sufficient
  rw [contrast _ _ _ p]
  cases a.facts.inBusiness <;> cases Ground.prevented .text a t <;>
    simp <;> omega

end Dogma.Redress.Fault.Protection
