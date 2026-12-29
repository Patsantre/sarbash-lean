import Dogma.RiskCeiling
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Indemnify

theorem intended (w a i xs x) (h : x ∈ relevant w a i xs) :
    roles a=true ∧ x.beneficiary=link a ∧ x.subject=a.subject ∧
    x.bearer=holder a a.subject := by
  obtain ⟨_,_,_,_,_,_,_,_,s,d,_,_,_,_,r,p⟩ := (related ..).mp ((selected ..).mp h).2.1
  exact ⟨r,p,s,d⟩

theorem belongsToOne (w a i xs x u b j ys) (m : x∈relevant w a i xs) (n : x∈relevant u b j ys) :
    a.group.claimant.person=b.group.claimant.person ∧
    a.group.obligor.person=b.group.obligor.person ∧
    a.contract=b.contract ∧ a.main=b.main ∧ a.duty=b.duty ∧ a.subject=b.subject := by
  obtain ⟨_,k,l,_⟩ := intended _ _ _ _ _ m
  obtain ⟨_,p,q,_⟩ := intended _ _ _ _ _ n
  obtain ⟨r,s,t,e⟩ := Link.mk.inj (k.symm.trans p)
  have a1 := (original _ _ _ _ _ m).2
  have a2 := (original _ _ _ _ _ n).2
  exact ⟨s,r,(a1.1.trans a1.2.1).symm.trans (a2.1.trans a2.2.1),t,e,l.symm.trans q⟩

theorem thirdPerson (w) (a : Agreement) (i xs x c k) (s : a.subject=.indirect c k)
    (h : x∈relevant w a i xs) :
    x.bearer=c ∧ x.beneficiary.recipient=a.group.claimant.person ∧
    x.bearer≠x.beneficiary.recipient ∧ x.bearer≠x.beneficiary.payer := by
  obtain ⟨r,m,_,d⟩ := intended _ _ _ _ _ h
  simp [roles,s] at r
  simp [m,d,s,holder,link,r]

theorem notCompany (w) (a : Agreement) (i xs fixed x c k) (s : a.subject=.indirect c k)
    (h : amount w a i xs fixed=some x) :
    c≠a.group.claimant.person ∧ c≠a.group.obligor.person := by
  have p := ((estimate ..).mp h).1
  simpa [roles,s] using p

namespace Trials

def purchaser (k : Person) :=
  {court with group:={corporate with claimant:={privateBuyer with person:=k}}}

def forOther := (purchaser 8)
def updated := bundle.map fun x => {x with beneficiary:=link forOther}

theorem indirect :
    claim window court (event court) bundle=some 80000 ∧
    applied (purchaser 3)=none ∧ applied forOther=some 0 ∧
    claim window forOther (event court) updated=some 80000 ∧
    applied {court with group:={corporate with obligor:=org 3}}=none ∧
    applied {court with group:={corporate with obligor:=org 7}}=some 0 ∧
    applied {court with main:=49}=some 0 ∧ applied {court with duty:=87}=some 0 ∧
    claim window court (event court) updated=some 0 ∧
    volume (obligation forOther 80000) cut [remit 2 25000]=0 ∧
    volume (obligation forOther 80000) cut [remit 8 25000]=25000 ∧
    volume (obligation forOther 80000) cut [remit 3 25000]=0 := by
  repeat' first | apply And.intro | rfl

def separateCompany : Agreement := {purchaser 3 with subject:=.own 17, group:={corporate with claimant:={org 3 with business:=true},obligor:={org 1 with business:=true}}}

theorem ownLoss :
    claim window separateCompany (event separateCompany) bundle=some 0 ∧
    claim window separateCompany (event separateCompany) [loss separateCompany 22 100]=some 80 ∧
    look .inclusive {valuation with group:=(purchaser 3).group} burden=none ∧
    look .inclusive valuation burden=some 20 ∧ look .inclusive tax burden=some 60 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify
