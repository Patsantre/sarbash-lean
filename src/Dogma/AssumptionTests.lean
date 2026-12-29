import Dogma.Assumption
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000
namespace Dogma.Assumption.Trials
open Obligations.DebtAssumption Cession.Archive

def pact (who : Signers) (date : Option Nat := none) (originalBusiness := true)
    (term := Clause.ordinary) (newBusiness := true) : Pact :=
  {ref:=⟨17,21,91,4,1,6,7⟩,signers:=who,business:=⟨true,originalBusiness,newBusiness⟩,clause:=term,
   notBefore:=date.map (fun n => ⟨n,0⟩)}

def two := pact .debtors
def partyRole (a : Pact) (xs : List Person) (m := Motive.group) (v := Scope.originalParties) :=
  agrees v a xs m

def original : Bond := ⟨21,17,5,.agreement,6,1,.doAct,.thing 42,100⟩
theorem people :
    partyRole two [6,7] = true ∧ partyRole two [6,1] = false ∧
    partyRole (pact .creditorAndIncoming) [1,7] = true ∧
    partyRole (pact .creditorAndIncoming none false) [1,7] .compete = false ∧
    partyRole (pact .creditorAndIncoming none true .ordinary false) [1,7] = true ∧
    partyRole (pact .creditorAndIncoming none true .ordinary false) [1,7] .group .allThree = false ∧
    partyRole (pact .three none false) [1,6,7] = true ∧
    partyRole (pact .three) [1,7] = false ∧
    (oweDelivery .guarantee original 7).map Bond.debtor = [6] ∧
    (oweDelivery .delegate original 7).map Bond.debtor = [6] ∧
    (oweDelivery .acceptance original 7).map Bond.debtor = [6,7] ∧
    (reading original 7 .literalCreditor).creditor = 7 ∧ (reading original 7 .newDebtor).creditor = 1 := by
  repeat' first | apply And.intro | rfl

def letter (d : Nat) := Letter.mk two.ref 7 1 ⟨4,0⟩ (some ⟨d,0⟩) ⟨d,0⟩
def atSix (l : Letter) (c := EvidenceOfConsent.inAdvance true true ⟨1,0⟩) (seen := 10) :=
  decideOn two ⟨3,0⟩ ⟨6,0⟩ ⟨seen,0⟩ c l

theorem pending :
    atSix (letter 9) = .wait ∧ atSix (letter 5) = .changed ⟨5,0⟩ ∧
    atSix (letter 5) .missing = .void ∧ atSix (letter 5) .unknown = .unknown ∧
    atSix {letter 5 with established:=⟨9,0⟩} (.inAdvance true false ⟨1,0⟩) 6 = .unknown ∧
    atSix {letter 5 with recipient:=6} = .wait ∧
    atSix {letter 5 with ref:={two.ref with incoming:=8}} = .wait ∧
    atSix {letter 5 with ref:={two.ref with version:=9}} = .wait ∧
    atSix {letter 5 with sent:=⟨2,0⟩} = .wait ∧
    atSix {letter 5 with delivered:=none} = .wait := by
  repeat' first | apply And.intro | rfl

def gathered (a : Pact) (day : Nat) : Record :=
  {completeThrough:=⟨10,0⟩,assents:=a.simultaneous ⟨day,0⟩}

def prior (a : Pact) (date version : Nat) (sign := 2) (sent := 3) (binding := true) : Record :=
  {gathered a sign with
   messages:=[⟨{a.ref with version:=version},.completedTransfer,7,1,⟨sent,0⟩,.received ⟨date,0⟩,⟨date,0⟩⟩]
   advance:=[⟨44,17,21,1,6,some [7],⟨1,0⟩,none,binding⟩]}

def actual (a : Pact) (f : Record) (cut : Nat) (seen := 10) :=
  a.decide f ⟨cut,0⟩ ⟨seen,0⟩
def late (a : Pact) (d : Nat) : Record :=
  {gathered a 2 with messages:=[a.directConsent ⟨d,0⟩]}
def code (r : Decision) : Option Nat := match r.finding with
  | .notAgreed => some 5 | .noConsent => some 1 | .awaitingNotice => some 2
  | .notYetEffective => some 3 | .transferred => some 4 | _ => none

def compare (t day delay : Nat) : Option (List Nat) := do
  let a := pact .debtors (some delay)
  let .ok after := actual a (late a day) t | none
  let .ok before := actual a (prior a day 4) t | none
  if after.mode != before.mode || after.effective != before.effective then none else
   return [← code after,← code before,(after.mode== .originalOnly).toNat,(after.mode== .replacement).toNat,
      (after.effective.map (fun d => d.day)).getD 0]

def switch (t day ver : Nat) : Option (List Nat) := do
  let a := pact .debtors (some 6)
  let .ok b := actual a (prior a day ver) t | none
  return [← code b,if b.mode== .replacement then a.ref.incoming else a.ref.original,
     (b.effective.map (fun d => d.day)).getD 0]

def revoked (binding : Bool) :=
  {prior two 5 4 3 4 binding with
    withdrawals:=[⟨44,1,6,⟨2,0⟩,.received ⟨2,1⟩,⟨2,2⟩⟩,⟨44,1,7,⟨2,0⟩,.received ⟨2,1⟩,⟨2,2⟩⟩]}

theorem onEvidence :
    atSix (letter 5) (.now ⟨5,0⟩) 2=.impossibleDates ∧
    actual two (late two 5) 6 2=.error .chronology ∧
    atSix (letter 5) (.now ⟨5,0⟩) 6=.changed ⟨5,0⟩ ∧
    (actual two (late two 5) 6 6).toOption.bind Decision.effective=some ⟨5,0⟩ ∧
    atSix (letter 5) .missing 6=.void ∧ atSix (letter 5) .unknown 6=.unknown := by
  repeat' first | apply And.intro | rfl

theorem times :
    compare 3 4 6 = some [1,2,1,0,0] ∧ compare 4 4 6 = some [3,3,1,0,0] ∧
    compare 6 4 6 = some [4,4,0,1,6] ∧
    switch 6 4 9 = some [2,6,0] ∧ switch 6 4 4 = some [4,7,6] ∧
    (actual two (prior two 9 4 3 4) 6).toOption.map Decision.finding = some .awaitingNotice ∧
    (actual two (prior two 9 4 3 4) 6 6) = .error .delivery ∧
    (actual two (revoked true) 6).toOption.bind Decision.effective = some ⟨5,0⟩ ∧
    (actual two (revoked false) 6).toOption.map Decision.finding = some .noConsent := by
  repeat' first | apply And.intro | rfl

def assentPair (a : Pact) (stamp : Moment) : Record :=
  {completeThrough:=clock stamp,assents:=a.simultaneous (clock stamp)}
theorem signed (a : Pact) (d t : Moment) (h : parties a=true) :
    a.signed (assentPair a d) (clock t) = if t.earlier d then none else some (clock d) := by
  simp [parties,Bool.and_eq_true] at h
  rw [Agreement.signed_simultaneous a (assentPair a d) (clock d) (clock t) rfl h.1.1 h.1.2 h.2,
    chronology]
end Dogma.Assumption.Trials
