import Dogma.RiskTrials
set_option autoImplicit false
namespace Dogma.Indemnify

theorem original (w a i xs x) (h : x∈relevant w a i xs) :
    x.event=i.key ∧ x.contract=i.contract ∧ i.contract=a.contract ∧
    x.risk=i.risk ∧ i.risk=a.risk ∧ x.target=i.target ∧ i.target=a.target ∧
    x.incidentDate=i.date ∧ x.bearer=holder a a.subject := by
  obtain ⟨k,d,b,t,p,g,s,e,_,y,_⟩ := (related ..).mp ((selected ..).mp h).2.1
  exact ⟨k,d,d.symm.trans b,g,g.symm.trans s,t,t.symm.trans p,e,y⟩

theorem allFiles (v l w a i xs b n) (h : obligationAmount v l w a i xs b=some n) :
    Many.Distinct (xs.map Loss.id) := by
  rw [← Many.distinct_iff]
  cases g : Many.distinct (xs.map Loss.id) <;> simp [obligationAmount,g] at h ⊢

namespace Trials
def byContract := {court with contract:=32}
def submitted (ys : List Loss) := claim window court (event court) ys
theorem references :
    submitted [legalFees]=some 64000 ∧
    submitted [legalFees,{legalFees with bearer:=2}]=none ∧
    submitted [legalFees,{legalFees with related:=false}]=none ∧
    submitted [legalFees,{legalFees with gross:=7}]=none ∧
    submitted [legalFees,{legalFees with contract:=32}]=none ∧
    submitted [legalFees,{expert with id:=21,since:=day 20}]=none ∧
    submitted [legalFees,expert,{expert with related:=false}]=none ∧
    submitted [legalFees,{legalFees with id:=37}]=none ∧
    submitted [{legalFees with related:=false}]=some 0 ∧
    submitted [{legalFees with event:=37}]=some 0 ∧
    submitted [{legalFees with target:=2}]=some 0 ∧
    submitted [{legalFees with risk:=.impossibility}]=some 0 ∧
    submitted [{legalFees with incidentDate:=day 4}]=some 0 ∧
    claim window byContract (event byContract) bundle=some 0 ∧
    claim window byContract (event byContract)
      [{legalFees with contract:=32},{expert with contract:=32}]=some 80000 ∧
    claim window court {event court with date:=day 6} bundle=some 0 ∧
    claim window court {event court with separateBreach:=true} bundle=some 80000 := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Indemnify
