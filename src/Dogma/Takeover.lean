import Dogma.AssumptionHearing
import Dogma.AssumptionWills
import Dogma.AssumptionWordOrder




set_option autoImplicit false
namespace Dogma.Assumption.Takeover
open Obligations.DebtAssumption
structure Text where
  ref : Ref Key Person
  subject : Bond
  business : Business
  clause : Clause
  delay : Option Moment
  deriving DecidableEq

structure Signature where
  text : Text
  who : Person
  time : Moment

def pact (a : Text) : Pact :=
  ⟨a.ref,.creditorAndIncoming,a.business,a.clause,a.delay.map Cession.Archive.clock⟩
def signatures (a : Text) (xs : List Signature) : List Wills.Entry :=
  (xs.filter (fun x => x.text==a)).map fun x => ⟨x.text.ref,x.who,Cession.Archive.clock x.time⟩

theorem matchesText (a xs d p) : Wills.Voted (pact a) (signatures a xs) d p ↔
    ∃ x∈xs,x.text=a ∧ x.time.through d=true ∧ x.who=p := by
  simp only [Wills.Voted,signatures,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨y,⟨x,⟨l,h⟩,rfl⟩,_,k,q⟩
    exact ⟨x,l,h,k,q⟩
  rintro ⟨x,l,h,k,q⟩
  exact ⟨_,⟨x,⟨l,h⟩,rfl⟩,by simp [pact,h],k,q⟩




def fits (a : Text) :=
  let b := a.subject
  b.key==a.ref.debt && b.deal==a.ref.contract && b.creditor==a.ref.creditor &&
    b.debtor==a.ref.original && (b.conduct==Mode.doAct || a.clause==.release) && decide (0<b.units)

def Subject (a : Text) :=
  let b := a.subject
  b.key=a.ref.debt ∧ b.deal=a.ref.contract ∧ b.creditor=a.ref.creditor ∧
    b.debtor=a.ref.original ∧ (b.conduct=.doAct ∨ a.clause=.release) ∧ 0<b.units

theorem subject (a) : fits a=true ↔ Subject a := by simp [fits,Subject,and_assoc]

def begins (a : Text) (s : Moment) := a.delay.elim s (Cession.Prospect.maxTime s)
def effective (v : Scope) (a : Text) (xs : List Signature) (t : Moment) :=
  if fits a then
    ((Wills.formed v (pact a) (signatures a xs) t).map (begins a)).filter (·.through t)
  else none

def Made (v : Scope) (a : Text) (xs : List Signature) (t d : Moment) :=
  Subject a ∧ d.through t=true ∧ Wills.Ordinary (pact a) (signatures a xs) t ∧
    ∃ s,Wills.Candidate v (pact a) (signatures a xs) t s ∧
      (∀ k,Wills.Candidate v (pact a) (signatures a xs) t k → s.through k=true) ∧
      begins a s=d

theorem made (v a xs t d) : effective v a xs t=some d ↔ Made v a xs t d := by
  have prior : (∃ s,Wills.formed v (pact a) (signatures a xs) t=some s ∧ begins a s=d) ↔
      Wills.Ordinary (pact a) (signatures a xs) t ∧
        ∃ s,Wills.Candidate v (pact a) (signatures a xs) t s ∧
          (∀ k,Wills.Candidate v (pact a) (signatures a xs) t k → s.through k=true) ∧
          begins a s=d := by
    simp only [Wills.first_iff]
    exact ⟨fun ⟨s,⟨i,b,q⟩,w⟩ => ⟨i,s,b,q,w⟩,fun ⟨i,s,b,q,w⟩ => ⟨s,⟨i,b,q⟩,w⟩⟩
  rw [Made,←prior]
  cases g : fits a <;> cases h : Wills.formed v (pact a) (signatures a xs) t <;>
    simp [effective,←subject,g,h,Option.filter]
  rintro rfl
  rfl

theorem date (a : Text) (s t : Moment) :
    (begins a s).through t=true ↔ s.through t=true ∧ ∀ u,a.delay=some u → u.through t=true := by
  cases g : a.delay <;> simp [begins,g,Option.elim,Cession.Prospect.maxTime]
  split <;> simp only [Moment.before_iff,Moment.through_iff] at * <;> omega

theorem partiesAt (v a xs t d) (k : Made v a xs t d) :
    a.business.creditor=true ∧ a.business.original=true ∧
    (v=.originalParties ∨ a.business.incoming=true) ∧
    (∀ p,p=a.ref.creditor ∨ p=a.ref.incoming →
      ∃ x ∈ xs,x.text=a ∧ x.time.through d=true ∧ x.who=p) ∧
    (∀ u,a.delay=some u → u.through d=true) ∧
    ¬ Wills.Voted (pact a) (signatures a xs) t a.ref.original := by
  obtain ⟨_,_,ord,s,w,_,rfl⟩ := k
  obtain ⟨⟨u,o,_⟩,p,b⟩ := w.2.2
  obtain ⟨i,j,l⟩ := b rfl
  have same : (begins a s).through (begins a s)=true := by simp [Moment.through_iff]
  obtain ⟨q,z⟩ := (date ..).mp same
  refine ⟨i,j,l,?_,z,?_⟩
  · intro person h
    have yes := p person (by simp [pact,Agreement.participants,h])
    obtain ⟨x,e,g,y,m⟩ := (matchesText ..).mp yes
    refine ⟨x,e,g,?_,m⟩
    simp only [Moment.through_iff] at q y ⊢
    omega
  intro h
  have e := ord _ h
  simp [pact,Agreement.participants] at e u o
  exact e.elim u o
end Dogma.Assumption.Takeover
