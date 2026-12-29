import Dogma.OffsetLocalCut
import Dogma.OffsetLocalDue
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 44000
namespace Dogma.Offset.Register.Audit.Catalog.Trial
def dispatch : Policy := {law:={checkAt:=.sent}}
def waitRule : Policy := {law:={view:={early:=.carryForward}}}
def papersFor (f : Hearing.File) (grant := true) : Source :=
  {source f f with entries:=[lot f.d.active (grant && f.d.active.permittedEarly),
    {lot f.d.passive with setting:=none}]}
def alone (t : Term) (p : Policy := {}) (claim := false)
    (active := a) (grant := true) (cut:=Moment.mk 6 0) :=
  let f := {act active {b with term:=t,permittedEarly:=claim} 22 with canPrepay:=claim}
  balances (papersFor f grant) p .either [received f] cut [(201,7),(202,7)]
def after := Term.on ⟨5,2⟩
def same := Term.on ⟨5,1⟩

theorem matured :
    alone b.term=part ∧ alone .missing=part ∧ alone .demand=part ∧
    alone same=part ∧ alone after=.error (.earlyData [42]) ∧
    alone after (cut:=⟨5,0⟩)=no ∧
    alone same dispatch=.error (.earlyData [42]) ∧
    alone after waitRule=.error (.earlyData [42]) ∧
    alone same waitRule=wrongTitle .unresolved := by
  repeat' first | apply And.intro | rfl

theorem priority :
    alone b.term {} true=defect .missing ∧
    alone b.term {} false late=part ∧ alone b.term {} false late false=defect .active ∧
    simple again=part ∧ simple (act a {advance with permittedEarly:=false} 22)=no ∧
    alone advance.term=.error (.earlyData [42]) ∧
    via {lot b with setting:=(lot a).setting}=defect .anotherDebt := by
  repeat' first | apply And.intro | rfl

theorem clock :
    Hearing.point waitRule.law (toggle q false) ⟨5,1⟩=⟨5,1⟩ ∧
    Hearing.point waitRule.law (toggle q true) ⟨5,1⟩=⟨5,1⟩ ∧
    Hearing.point waitRule.law (toggle again false) ⟨5,1⟩=⟨7,1⟩ ∧
    Hearing.point waitRule.law (toggle again true) ⟨5,1⟩=⟨5,1⟩ ∧
    Hearing.point dispatch.law q ⟨5,1⟩=⟨1,0⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Catalog.Trial
