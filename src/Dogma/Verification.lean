import Dogma.Recipient



set_option autoImplicit false
namespace Dogma.Verification

structure Limits where
  agreement : Bool := false
  usage : Bool := false
  nature : Bool := false
  deriving DecidableEq, Repr

def demandProof (l : Limits) := !(l.agreement || l.usage || l.nature)
def DutyToShow (l : Limits) (requested : Bool) := demandProof l && requested
def exposure (l : Limits) (requested : Bool) := demandProof l && !requested

theorem ask_iff (l : Limits) : demandProof l = true ↔
    l.agreement = false ∧ l.usage = false ∧ l.nature = false := by
  simp [demandProof,Bool.or_eq_false_iff,and_assoc]

theorem provide_iff (l : Limits) (requested : Bool) :
    DutyToShow l requested = true ↔ requested = true ∧
      l.agreement = false ∧ l.usage = false ∧ l.nature = false := by
  rw [DutyToShow,Bool.and_eq_true,ask_iff,and_comm]

theorem risk_iff (l : Limits) (requested : Bool) :
    exposure l requested = true ↔ requested = false ∧
      l.agreement = false ∧ l.usage = false ∧ l.nature = false := by
  rw [exposure,Bool.and_eq_true,ask_iff,and_comm]
  cases requested <;> simp

inductive Form where | simple | notarial | none
  deriving DecidableEq, Repr

structure Presentation where
  bond : Bond
  named : Person
  person : Person
  identified : Bool
  time : Moment
  form : Form
  authenticSignature : Evidence
  managerSigned : Bool
  lawException : Bool
  handedByPrincipal : Bool
  agreementNames : List Person
  ready : Bool
  deriving DecidableEq, Repr



def ordinaryWriting (p : Presentation) :=
  p.form == .simple && p.managerSigned

def personKnown (p : Presentation) := p.identified && p.person == p.named

def identityOnly (p : Presentation) :=
  p.handedByPrincipal || p.agreementNames.any (· == p.named)

theorem known_iff (p : Presentation) : personKnown p = true ↔
    p.identified = true ∧ p.person = p.named := by simp [personKnown]

inductive Method where | fromPrincipal | sealed | selfReport
  deriving DecidableEq, Repr

structure Confirmation where
  byWhom : Person
  addressedTo : Person
  who : Person
  forKey : Key
  method : Method
  deriving Repr, DecidableEq



def verified (p : Presentation) (t : Moment) (x : Item Confirmation) :=
  personKnown p && x.deal == p.bond.deal && x.what.byWhom == p.bond.creditor &&
  x.what.addressedTo == p.bond.debtor && x.what.who == p.named && x.what.forKey == p.bond.key &&
  (x.what.method == .fromPrincipal || x.what.method == .sealed) && x.time.through t

def Proved (p : Presentation) (t : Moment) (x : Item Confirmation) :=
  p.identified=true ∧ p.person=p.named ∧ x.deal = p.bond.deal ∧ x.what.byWhom = p.bond.creditor ∧
    x.what.addressedTo = p.bond.debtor ∧ x.what.who = p.named ∧ x.what.forKey = p.bond.key ∧
    (x.what.method = .fromPrincipal ∨ x.what.method = .sealed) ∧ x.time.through t = true

theorem proof_iff (p : Presentation) (t : Moment) (x : Item Confirmation) :
    verified p t x = true ↔ Proved p t x := by simp [verified,Proved,known_iff,and_assoc]

def special (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :=
  personKnown p && p.time.through t && p.person != p.bond.creditor && p.named != p.bond.creditor &&
    p.form == .simple && !p.lawException && !identityOnly p && !xs.any (verified p t)

def Waiting (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :=
  p.identified=true ∧ p.person=p.named ∧ p.time.through t = true ∧ p.person ≠ p.bond.creditor ∧ p.named ≠ p.bond.creditor ∧
    p.form = .simple ∧ p.lawException = false ∧ p.handedByPrincipal = false ∧
    p.named ∉ p.agreementNames ∧ ¬ ∃ x ∈ xs, Proved p t x

theorem wait_iff (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :
    special p t xs = true ↔ Waiting p t xs := by
  have no {α : Type} (ys : List α) (q : α → Bool) :
      ys.any q = false ↔ ¬ ∃ y ∈ ys, q y = true := by
    rw [← List.any_eq_true]
    cases ys.any q <;> decide
  simp [special,Waiting,identityOnly,no,proof_iff,known_iff,and_assoc]

def protectedWait (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :=
  special p t xs && p.ready

theorem delay_iff (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :
    protectedWait p t xs = true ↔ Waiting p t xs ∧ p.ready = true := by
  rw [protectedWait,Bool.and_eq_true,wait_iff]

def paper : Presentation :=
  ⟨Recipient.debt,99,99,true,⟨4,2⟩,.simple,.unknown,true,false,false,[],true⟩
def response (who : Person) (s : Method) : Item Confirmation :=
  ⟨42,3,⟨6,1⟩,⟨20,10,who,7,s⟩⟩

theorem requests :
    demandProof {} = true ∧ DutyToShow {} false = false ∧ exposure {} false = true ∧
    DutyToShow {} true = true ∧ demandProof {usage:=true} = false ∧
    exposure {agreement:=true} false = false ∧ DutyToShow {nature:=true} true = false ∧
    demandProof {nature:=true} = false ∧ special paper ⟨5,1⟩ [] = true := by decide

theorem untilConfirmed :
    protectedWait paper ⟨4,1⟩ [] = false ∧
    protectedWait paper ⟨6,0⟩ [response 99 .fromPrincipal] = true ∧
    protectedWait paper ⟨6,1⟩ [response 99 .fromPrincipal] = false ∧
    protectedWait paper ⟨6,1⟩ [response 99 .sealed] = false ∧
    protectedWait paper ⟨6,1⟩ [response 99 .selfReport] = true ∧
    protectedWait paper ⟨6,1⟩ [response 98 .sealed] = true ∧
    protectedWait {paper with ready:=false} ⟨6,1⟩ [] = false ∧
    special {paper with ready:=false} ⟨6,1⟩ [] = true := by decide

theorem exemptions :
    special {paper with handedByPrincipal:=true} ⟨5,0⟩ [] = false ∧
    special {paper with agreementNames:=[99]} ⟨5,0⟩ [] = false ∧
    special {paper with agreementNames:=[98]} ⟨5,0⟩ [] = true ∧
    special {paper with lawException:=true} ⟨5,0⟩ [] = false ∧
    special {paper with person:=20} ⟨5,0⟩ [] = false ∧
    personKnown {paper with handedByPrincipal:=true,person:=98} = false ∧
    personKnown {paper with handedByPrincipal:=true} = true := by decide





def concordant (p : Presentation) (m : Recipient.Capacity) :=
  match m with
  | .valid | .period .. | .revoked .. => p.authenticSignature.allows true
  | .forged => p.authenticSignature.allows false
  | .none => p.authenticSignature != .conflict

def outcome (p : Presentation) (m : Recipient.Capacity) (t : Moment) :=
  let b := p.bond
  let d : Item Delivery := ⟨71,b.deal,p.time,⟨b.key,b.debtor,p.person,b.object,b.units⟩⟩
  let f : Recipient.File := ⟨b,[⟨p.named,b.creditor,b.key,b.deal,m⟩],[],true⟩
  (ordinaryWriting p,personKnown p,if concordant p m then Recipient.routed .author f d [] t else none)

def stillOwed (b : Bond) (a : Account) :=
  if a.openAmount = 0 then none else some ({b with units:=a.openAmount} : Bond).answer

theorem remains (b : Bond) (a : Account) (d : Demand) :
    stillOwed b a = some d ↔ 0 < a.openAmount ∧
    d = ⟨b.creditor,b.debtor,b.conduct,b.object,a.openAmount⟩ := by
  by_cases h : a.openAmount = 0
  · simp [stillOwed,h]
  · simp [stillOwed,h,Nat.pos_of_ne_zero h,Bond.answer,eq_comm]

theorem sameDocument :
    outcome paper .valid ⟨4,2⟩ = (true,true,some ⟨100,0,0⟩) ∧
    outcome paper .forged ⟨4,2⟩ = (true,true,some ⟨0,100,0⟩) := by decide



def agreedWait (p : Presentation) (t : Moment) (specialChannel : Bool)
    (xs : List (Item Confirmation)) :=
  if specialChannel then personKnown p && p.ready && !p.handedByPrincipal && p.time.through t
  else protectedWait p t xs

inductive Check where | notYet | identifyFirst | specialWait | notEstablished
  deriving Repr, DecidableEq

def screening (p : Presentation) (t : Moment) (xs : List (Item Confirmation)) :=
  if !p.time.through t then Check.notYet
  else if !personKnown p then .identifyFirst
  else if protectedWait p t xs then .specialWait else .notEstablished

theorem notNamed (p : Presentation) (t : Moment) (xs : List (Item Confirmation))
    (now : p.time.through t=true) (diff : p.person≠p.named) :
    screening p t xs=.identifyFirst ∧ protectedWait p t xs=false := by
  simp [screening,now,personKnown,diff,protectedWait,special]

theorem stranger :
    screening {paper with person:=98} ⟨6,1⟩ [response 99 .sealed]=.identifyFirst ∧
    screening {paper with person:=98} ⟨6,1⟩ [response 98 .sealed]=.identifyFirst ∧
    screening paper ⟨6,1⟩ [response 98 .sealed]=.specialWait ∧
    screening paper ⟨6,1⟩ [response 99 .sealed]=.notEstablished := by decide

theorem channel :
    agreedWait paper ⟨6,1⟩ true [response 99 .fromPrincipal] = true ∧
    agreedWait paper ⟨6,1⟩ false [response 99 .fromPrincipal] = false := by decide
end Dogma.Verification
