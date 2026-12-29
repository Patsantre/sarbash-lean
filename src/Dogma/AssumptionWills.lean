import Dogma.AssumptionMarks
import Dogma.OffsetLetter


set_option autoImplicit false
namespace Dogma.Assumption.Wills
open Obligations.DebtAssumption Cession.Archive
abbrev Entry := Assent Key Person
def moment (x : Entry) : Moment := ⟨x.effective.day,x.effective.withinDay⟩

def people (a : Pact) (xs : List Entry) (t : Moment) :=
  (xs.filter (fun x => x.ref==a.ref && (moment x).through t)).map Assent.signer

def Voted (a : Pact) (xs : List Entry) (t : Moment) (p : Person) :=
  ∃ x ∈ xs, x.ref=a.ref ∧ (moment x).through t=true ∧ x.signer=p

theorem people_iff (a xs t p) : p ∈ people a xs t ↔ Voted a xs t p := by
  simp [people,Voted,List.mem_map,List.mem_filter,and_assoc]

def clear (a : Pact) (xs : List Entry) (t : Moment) :=
  (people a xs t).all (fun p => decide (p ∈ a.participants))

def Ordinary (a : Pact) (xs : List Entry) (t : Moment) :=
  ∀ p, Voted a xs t p → p ∈ a.participants

def Ready (v : Scope) (a : Pact) (xs : List Entry) (t : Moment) :=
  (a.ref.original≠a.ref.creditor ∧ a.ref.original≠a.ref.incoming ∧
    a.ref.creditor≠a.ref.incoming) ∧
    (∀ p ∈ a.participants, Voted a xs t p) ∧
    (a.signers=.creditorAndIncoming → a.business.creditor=true ∧
      a.business.original=true ∧ (v=.originalParties ∨ a.business.incoming=true))

theorem all_iff (a xs t) : clear a xs t=true ↔ Ordinary a xs t := by
  simp [clear,List.all_eq_true,Ordinary,people_iff]

theorem ready_iff (v a xs t) : agrees v a (people a xs t) .other=true ↔ Ready v a xs t := by
  cases e : a.signers <;> simp [agrees,parties,List.all_eq_true,people_iff,business,Ready,e,and_assoc]

def stamps (v : Scope) (a : Pact) (xs : List Entry) (cut : Moment) :=
  ((xs.filter fun x => x.ref==a.ref && (moment x).through cut &&
    agrees v a (people a xs (moment x)) .other)).map moment

def Candidate (v a xs cut d) :=
  (∃ x ∈ xs, x.ref=a.ref ∧ moment x=d) ∧ Moment.through d cut=true ∧ Ready v a xs d

theorem stamp_iff (v a xs cut d) : d ∈ stamps v a xs cut ↔ Candidate v a xs cut d := by
  simp only [stamps,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,ready_iff,Candidate]
  constructor
  · rintro ⟨x,⟨h,⟨⟨g,f⟩,w⟩⟩,rfl⟩
    exact ⟨⟨x,h,g,rfl⟩,f,w⟩
  · rintro ⟨⟨x,h,g,rfl⟩,f,w⟩
    exact ⟨x,⟨h,⟨⟨g,f⟩,w⟩⟩,rfl⟩

def formed (v a xs t) :=
  if clear a xs t then Offset.Cut.earliest (stamps v a xs t) else none

theorem first_iff (v a xs t d) : formed v a xs t=some d ↔
    Ordinary a xs t ∧ Candidate v a xs t d ∧
      ∀ k, Candidate v a xs t k → d.through k=true := by
  cases h : clear a xs t <;> simp [formed,h,←all_iff,Offset.Cut.first,stamp_iff]

theorem incoming (v a xs t d) (h : formed v a xs t=some d) :
    Voted a xs d a.ref.incoming := by
  apply ((first_iff ..).mp h).2.1.2.2.2.1
  cases e : a.signers <;> simp [Agreement.participants,e]




theorem prior (a : Pact) (d : Moment)
    (roles : parties a=true) (cl : a.clause=.ordinary) (delay : a.notBefore=none)
    (business : a.business.creditor=true ∧ a.business.original=true) :
    a.decide (Trials.assentPair a d) (clock d) (clock d) =
      .ok (match a.signers with
        | .debtors => ⟨.noConsent,.originalOnly,some (clock d),none,false⟩
        | .creditorAndIncoming => ⟨.transferred,.solidary,some (clock d),some (clock d),false⟩
        | .three => ⟨.transferred,.replacement,some (clock d),some (clock d),false⟩) := by
  have self : (clock d).before (clock d)=false := by simp [chronology,Moment.earlier]
  simp only [parties,Bool.and_eq_true,bne_iff_ne] at roles
  rw [Agreement.ordinary_decision a (Trials.assentPair a d) (clock d) (clock d) (clock d)
    none self self roles.1.1 roles.1.2 roles.2 cl rfl rfl rfl rfl (by simp)]
  cases a.signers <;> simp [ordinaryOutcome,business.1,business.2,delay,self,Option.elim,Id.run]

namespace Tests
open Assumption.Trials
def vote (who pos : Nat) (rev := 4) : Entry :=
  ⟨{two.ref with version:=rev},who,⟨3,pos⟩⟩
def day (k : Nat) : Moment := ⟨3,k⟩
def old (a : Pact) (xs : List Entry) (k := 8) :=
  a.signed {completeThrough:=clock (day k),assents:=xs} (clock (day k))
def checkPact (a : Pact) (xs : List Entry) (k := 8) (v := Scope.originalParties) :=
  formed v a xs (day k)
def pair := [vote 7 5,vote 6 3,vote 7 2 5,vote 7 4]
def participation := [vote 1 2,vote 7 4]
def enter := pact .creditorAndIncoming
def privateNew := pact .creditorAndIncoming none true .ordinary false

theorem revision :
    checkPact two pair=some (day 4) ∧ old two pair=some ⟨3,4⟩ ∧
    checkPact two pair 3=none ∧ old two pair 3=none ∧
    checkPact two (pair.reverse)=some (day 4) ∧
    checkPact two [vote 7 2 5,vote 6 3]=none ∧
    old two [vote 7 2 5,vote 6 3]=none ∧
    checkPact two [vote 7 2,vote 6 3]=some (day 3) ∧
    checkPact two (vote 1 7::pair)=none ∧
    old two (vote 1 7::pair)=some ⟨3,4⟩ ∧
    checkPact two (vote 1 7 5::pair)=some (day 4) := by
  repeat' first | apply And.intro | rfl

theorem shapes :
    checkPact enter participation=some (day 4) ∧
    checkPact enter [vote 1 2,vote 7 4 5]=none ∧
    checkPact privateNew participation=some (day 4) ∧
    checkPact privateNew participation 8 .allThree=none ∧
    checkPact (pact .creditorAndIncoming none false) participation=none ∧
    checkPact (pact .three none false) participation=none ∧
    checkPact (pact .three none false) (vote 6 5::participation)=some (day 5) ∧
    checkPact (pact .three none false) (vote 8 1::vote 6 5::participation)=none ∧
    checkPact enter (vote 6 5::participation)=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Assumption.Wills
