import Dogma.EntireBank
import Dogma.Defects



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Venue.Bank.Selection.ServiceRisk

def chose (k : Bool) (c : Case) (b : Service) :=
  exclusive k c b && Foreign.cashBond c.claim && decide (b∈offices c) &&
    consistent c b && b.client==c.claim.creditor &&
    b.chosenBy==c.claim.creditor && b.chosenBy != c.claim.debtor

def ByCreditor (k : Bool) (c : Case) (b : Service) :=
  Exclusive k c b ∧ Foreign.cashBond c.claim=true ∧ b∈offices c ∧
    Consistent c b ∧ b.client=c.claim.creditor ∧
    b.chosenBy=c.claim.creditor ∧ b.chosenBy≠c.claim.debtor

theorem chosen (k c b) : chose k c b=true ↔ ByCreditor k c b := by
  simp [chose,ByCreditor,exclusive_iff,consistent_iff,and_assoc]

def risk (k : Bool) (c : Case) (b : Service) :=
  if chose k c b then some c.claim.creditor else none

theorem allocation (k c b p) : risk k c b=some p ↔
    ByCreditor k c b ∧ p=c.claim.creditor := by
  simp [risk,Defects.if_result,chosen,eq_comm (a:=p)]

theorem notDebtor (k c b p) (h : risk k c b=some p) : p≠c.claim.debtor := by
  obtain ⟨⟨_,_,_,_,_,u,v⟩,rfl⟩ := (allocation ..).mp h
  exact u ▸ v

theorem unaffected (k : Bool) (c d : Case) (b : Service) (i : c.claim=d.claim)
    (j : offices c=offices d) : risk k c b=risk k d b := by
  simp [risk,chose,exclusive,consistent,i,j]

def atPlace (v : Voice) (k : Bool) (c : Case) (b : Service) :=
  if distinct c b && serves v c.claim.creditor b &&
    decide (b.site∈answers v .all false c) then risk k c b else none

theorem site (v k c b p) : atPlace v k c b=some p ↔
    Distinct c b ∧ serves v c.claim.creditor b=true ∧ Legal v .all false c b.site ∧
      ByCreditor k c b ∧ p=c.claim.creditor := by
  simp [atPlace,Defects.if_result,allocation,distinct_iff,answers_iff,and_assoc]

theorem preserved (k c b p) : institution k .choice c b=some p ↔
    risk k c b=some p ∧ serves .explanation c.claim.creditor b=true := by
  simp only [basis,allocation,Chosen,ByCreditor]
  constructor
  · rintro ⟨g,⟨x,y,z,h,u,v⟩,i,_⟩
    exact ⟨⟨⟨g,x,y,z,((serves_iff ..).mp h).1,u,v⟩,i⟩,h⟩
  rintro ⟨⟨⟨g,x,y,z,_,u,v⟩,i⟩,h⟩
  exact ⟨g,⟨x,y,z,h,u,v⟩,i,by simp⟩

theorem formerPlace (k c b p) : institution k .confirmedPlace c b=some p ↔
    atPlace .explanation k c b=some p := by
  rw [basis,site]
  constructor
  · rintro ⟨g,⟨x,y,z,h,u,v⟩,i,j⟩
    obtain ⟨a,_,_,l⟩ := j rfl
    exact ⟨a,h,l,⟨g,x,y,z,((serves_iff ..).mp h).1,u,v⟩,i⟩
  rintro ⟨a,h,l,⟨g,x,y,z,_,u,v⟩,i⟩
  exact ⟨g,⟨x,y,z,h,u,v⟩,i,fun _ => ⟨a,y,h,l⟩⟩

end Dogma.Venue.Bank.Selection.ServiceRisk
