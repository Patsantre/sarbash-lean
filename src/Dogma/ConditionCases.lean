import Dogma.Music
import Dogma.ConditionEvidence

set_option autoImplicit false
namespace Dogma.Conditions

inductive Objection where | agreement | undetermined
  deriving Repr, DecidableEq



def enrichment (a : Music.Engagement) (e : Item Delivery) (t : Moment) :=
  if Music.supported a e t then Objection.agreement else .undetermined

theorem defense (a : Music.Engagement) (e : Item Delivery) (t : Moment) :
    let q := Music.observed a t
    enrichment a e t = .agreement ↔ q.concert.time.through t=true ∧ Music.proper q = true ∧
      Music.assessable q e.time = true ∧ e ∈ q.payments ∧ Qualifies q.bonus e ∧
      e.uid ∈ q.voluntary ∧ Music.liked q e.time = true ∧
      ∃ n, Received q.bonus e.time q.payments n ∧ n ≤ q.bonus.units := by
  dsimp only
  simp only [enrichment,← Music.supported_iff]
  cases Music.supported a e t <;> decide

namespace Trials

def deal : OptionTerm := ⟨10,20,3,99,65,17,⟨1,0⟩,true⟩
def ballot : Item Incident := ⟨2,17,⟨2,3⟩,.vote 10 3⟩
def issued : Item Incident := ⟨3,17,⟨3,4⟩,.invoice 20 10 7⟩
def cut : Moment := ⟨4,0⟩
def b := Music.award
theorem reading :
    purchase .quotation .create deal [ballot] cut = none ∧
    purchase .commentary .create deal [ballot] cut = some (20,99,65) ∧
    purchase .quotation .use deal [ballot] cut = some (20,99,65) ∧
    purchase .commentary .create deal [{ballot with what:=.vote 20 3}] cut = none ∧
    purchase .commentary .create deal [ballot] ⟨2,2⟩ = none ∧
    purchase .commentary .create {deal with agreed:=false} [ballot] cut = none ∧
    supports .quotation ⟨17,⟨1,0⟩,.external 55,.alter,true,true⟩
      [⟨1,17,⟨2,0⟩,.external 55⟩] cut = true := by decide

theorem source :
    control b 10 false = .absolute 10 ∧ control b 20 false = .absolute 20 ∧
    control b 10 true = .mixed 10 ∧ control b 30 false = .outside ∧
    byInvoice b ⟨1,0⟩ ⟨3,3⟩ [issued] = false ∧ byInvoice b ⟨1,0⟩ ⟨3,4⟩ [issued] = true ∧
    byInvoice b ⟨1,0⟩ cut [{issued with what:=.invoice 20 10 8}] = false ∧
    byInvoice b ⟨1,0⟩ cut [{issued with what:=.invoice 30 10 7}] = false ∧
    b.answer = ⟨20,10,.doAct,.money 1,10⟩ := by decide

theorem debtFirst :
    byInvoice {b with conduct:=.abstain} ⟨1,0⟩ cut [issued]=false ∧
    byInvoice {b with debtor:=20} ⟨1,0⟩ cut [{issued with what:=.invoice 20 20 7}]=false ∧
    byInvoice {b with object:=.work 3} ⟨1,0⟩ cut [issued]=false ∧
    byInvoice {b with units:=0} ⟨1,0⟩ cut [issued]=false ∧
    byInvoice b ⟨1,0⟩ cut [issued]=true := by decide

open Music in
theorem laterConflict :
    let x := {full with payments:=full.payments ++ [{paid 7 10 with time:=⟨6,1⟩}]}
    let y := {full with approvals:=full.approvals ++ [{consent 4 with time:=⟨6,1⟩}]}
    enrichment x (paid 7 10) day=.agreement ∧ enrichment y (paid 7 10) day=.agreement ∧
    collectible .author x day=some 0 ∧ collectible .bindingApproval x day=some 0 ∧
    enrichment x (paid 7 10) ⟨6,1⟩=.undetermined ∧
    enrichment y (paid 7 10) ⟨6,1⟩=.undetermined ∧
    collectible .author y ⟨6,1⟩=none ∧ collectible .bindingApproval x ⟨6,1⟩=none := by decide

def mortgage : Acceleration := ⟨true,true,true,100,100⟩
theorem limits :
    fallingRate 10 8 15 = some 12 ∧ fallingRate 10 11 15 = none ∧
    fallingRate 10 7 15 = none ∧ challenged mortgage = true ∧ triggered mortgage = false ∧
    triggered {mortgage with currentPrice:=80} = true ∧
    challenged {mortgage with currentPrice:=80} = true ∧
    byLoss {mortgage with currentPrice:=80} = false ∧
    challenged {mortgage with citizen:=false} = false ∧
    enrichment Music.full (Music.paid 7 10) Music.day = .agreement ∧
    enrichment (Music.file 2 [Music.paid 7 11]) (Music.paid 7 11) Music.day = .undetermined := by decide

theorem conflict :
    purchase .commentary .create deal [ballot,{ballot with what:=.vote 10 4}] cut = none ∧
    purchase .commentary .create deal [ballot,{ballot with time:=⟨3,3⟩,what:=.vote 10 4}] cut = none ∧
    purchase .commentary .create deal [ballot,{ballot with uid:=4,what:=.vote 10 4}] cut = none ∧
    purchase .commentary .create deal [ballot,{ballot with time:=⟨5,3⟩,what:=.vote 10 4}] cut = some (20,99,65) ∧
    purchase .commentary .create deal [ballot,{ballot with uid:=4,time:=⟨3,3⟩,what:=.vote 10 4}]
      cut = some (20,99,65) ∧
    byInvoice b ⟨1,0⟩ cut [issued,{issued with what:=.invoice 20 10 8}] = false ∧
    byInvoice b ⟨1,0⟩ cut [issued,{issued with uid:=9,time:=⟨3,5⟩,what:=.invoice 20 10 8}] = true ∧
    byInvoice {b with key:=8} ⟨1,0⟩ cut [issued,{issued with what:=.invoice 20 10 8}] = false ∧
    enrichment Music.early Music.initial Music.day = .undetermined := by decide

end Trials
end Dogma.Conditions
