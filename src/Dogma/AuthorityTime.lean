import Dogma.Accelerate
import Dogma.OutsideRole
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

namespace Dogma.Offset.Delegated
open Foreign Actor

inductive Clock where | sent | served deriving Repr, DecidableEq
inductive Size where | whole | part deriving Repr, DecidableEq


def amount (d : Pair) := min (min d.passive.b.units d.active.b.units) d.notice.what.amount



def scenario (d : Pair) (a : Moment) (c : Clock) (s : Size) (t : Tender) : Tender :=
  let x := t.frame.proposal
  let n := if s=.part then amount d else d.passive.b.units
  let e := {x with time:=if c=.sent then d.notice.time else a,what:={x.what with units:=n}}
  {t with frame:={t.frame with proposal:=e}}

def authority (v : Offset.Reading) (d : Pair) (a : Moment) (c : Clock) (s : Size)
    (t : Tender) :=
  t.frame.principal == d.passive.b && t.frame.proposal.what.giver == d.active.b.creditor &&
  d.active.b.creditor != d.passive.b.debtor && d.active.b.debtor == d.passive.b.creditor &&
  t.frame.proposal.time == d.notice.time && d.passive.term == Term.on t.due &&
  (inFull t || (s==.part && t.frame.proposal.what.units==amount d)) &&
  documented d (scenario d a c s t) && must v.parties (scenario d a c s t)

def AuthorizedAt (v : Offset.Reading) (d : Pair) (a : Moment) (c : Clock) (s : Size)
    (t : Tender) :=
  t.frame.principal=d.passive.b ∧ t.frame.proposal.what.giver=d.active.b.creditor ∧
  d.active.b.creditor≠d.passive.b.debtor ∧ d.active.b.debtor=d.passive.b.creditor ∧
  t.frame.proposal.time=d.notice.time ∧ d.passive.term=.on t.due ∧
  (t.frame.proposal.what.units=t.frame.principal.units ∨
   s=.part ∧ t.frame.proposal.what.units=amount d) ∧
  EventKeys.Unique (paperKeys d (scenario d a c s t)) ∧
  Proper (scenario d a c s t) ∧ ∃ r, Cause v.parties (scenario d a c s t) r

theorem authorized_iff (v d a c s t) :
    authority v d a c s t=true ↔ AuthorizedAt v d a c s t := by
  simp [authority,AuthorizedAt,documented_iff,inFull,Foreign.required_iff,and_assoc]

def test (v : Offset.Reading) (d : Pair) (c : Clock) (s : Size) (cut : Moment) :=
  identified d && sameKind d.active d.passive &&
  d.notice.what.received.any fun a => d.notice.time.through a &&
    (operative v d a).through cut && available v d (operative v d a) &&
    d.delegated.any (authority v d a c s)

def lawful (v : Offset.Reading) (d : Pair) (c : Clock) (s : Size) (cut : Moment) : Prop :=
  Identified d ∧ d.active.b.object=d.passive.b.object ∧
  ((∃ k, d.active.b.object=.money k) ∨ (∃ g, d.active.b.object=.thing g) ∧ d.active.fungible=true ∧ d.passive.fungible=true) ∧
  ∃ a t, d.notice.what.received=some a ∧ d.delegated=some t ∧ d.notice.time.through a=true ∧
    (operative v d a).through cut=true ∧ Clear v d (operative v d a) ∧ AuthorizedAt v d a c s t

theorem test_iff (v d c s cut) : test v d c s cut=true ↔ lawful v d c s cut := by
  cases a : d.notice.what.received <;> cases k : d.delegated <;>
    simp [test,lawful,a,k,identified_iff,kind_iff,Option.any,available_iff,authorized_iff,and_assoc]

def account (v d c s cut) :=
  if test v d c s cut then close (sheet d).start d.notice.what.amount else none

theorem result (v d c s cut z) :
    account v d c s cut=some z ↔ lawful v d c s cut ∧
      Consumed (sheet d).start z d.notice.what.amount := by
  rw [← test_iff,← consume_iff]
  unfold account
  cases test v d c s cut <;> simp

theorem fullBalance (v d c s t b) : account v d c s t=some b ↔
    lawful v d c s t ∧ 0 < amount d ∧
    b=⟨d.passive.b.units-amount d,d.active.b.units-amount d,0,amount d⟩ := by
  rw [result,← consume_iff]
  simp only [close,sheet,Assets.start,amount]
  split <;> simp_all [eq_comm]
  all_goals omega

def late := request 60 60 (some ⟨10,1⟩) false
def part := {late with delegated:=some {grant false with partRules:=[⟨.terms,7,some 10,some 60⟩]}}
def endAt := Moment.mk 20 9

theorem permission :
    account {} late .sent .whole endAt=none ∧
    account {} late .served .whole endAt=some ⟨40,0,0,60⟩ ∧
    account {} late .served .part endAt=none ∧
    account {} part .served .part endAt=some ⟨40,0,0,60⟩ ∧
    account {} part .served .part ⟨10,0⟩=none ∧
    account {} good .sent .whole endAt=some ⟨40,0,0,60⟩ ∧
    account {} {good with delegated:=none} .served .whole endAt=none := by decide

theorem actual (v d a c s t) (ok : authority v d a c s t=true)
    (less : t.frame.proposal.what.units<t.frame.principal.units) :
    s=.part ∧ t.frame.proposal.what.units=amount d ∧
    (scenario d a c s t).frame.proposal.what=t.frame.proposal.what ∧
    must v.parties (scenario d a c s t)=true := by
  have k := ((authorized_iff ..).mp ok).2.2.2.2.2.2.1
  obtain ⟨rfl,eq⟩ := k.resolve_left (Nat.ne_of_lt less)
  exact ⟨rfl,eq,by simp [scenario,←eq],((Bool.and_eq_true ..).mp ok).2⟩

def offer (mandate : Bool) (n day allowed : Nat) : Tender :=
  let t := grant mandate
  {t with
    frame:={t.frame with proposal:={t.frame.proposal with what:={t.frame.proposal.what with units:=n}}}
    partRules:=[⟨.terms,7,some day,some allowed⟩]}

def presenting (t : Tender) (n := 60) (ask := 60) :=
  {request n ask (some ⟨10,1⟩) with delegated:=some t}

def proposed (t : Tender) (n := 60) (ask := 60) :=
  account {} (presenting t n ask) .sent .part endAt

theorem exactOffer :
    let piece := offer true 60 8 60
    let value := some (Bal.mk 40 0 0 60)
    must .listed piece=true ∧
    proposed piece=value ∧ proposed (offer true 100 8 60)=value ∧
    proposed (offer true 59 8 60)=none ∧ proposed (offer true 61 8 60)=none ∧
    proposed (offer true 60 9 60)=none ∧ proposed {piece with partRules:=[]}=none ∧
    proposed (offer false 60 8 60)=none ∧
    proposed (offer true 60 8 60) 60 61=value ∧
    proposed (offer true 60 8 60) 60 59=none ∧
    proposed (offer true 59 8 59) 60 59=some ⟨41,1,0,59⟩ ∧
    proposed (offer true 59 8 59) 59 60=some ⟨41,0,0,59⟩ ∧
    account {} (presenting piece) .sent .part ⟨10,0⟩=none ∧
    account {} (presenting piece) .sent .whole endAt=none ∧
    account {} (presenting (offer false 60 10 60)) .served .part endAt=value ∧
    account {} (presenting (offer false 60 10 60)) .sent .part endAt=none := by
  intro piece value; repeat' first | apply And.intro | rfl

theorem different :
    let x := offer true 60 8 60
    proposed {x with frame:={x.frame with proposal:={x.frame.proposal with deal:=18}}}=none ∧
    proposed {x with frame:={x.frame with proposal:={x.frame.proposal with
      what:={x.frame.proposal.what with recipient:=21}}}}=none ∧
    proposed {x with frame:={x.frame with proposal:={x.frame.proposal with
      what:={x.frame.proposal.what with giver:=31}}}}=none ∧
    openClaims (presenting x) {}=none ∧ proposed x=some ⟨40,0,0,60⟩ := by
  intro x; repeat' first | apply And.intro | rfl

end Dogma.Offset.Delegated

namespace Dogma.Accelerate
open DemandTime

inductive Reason where | absent | lost | worse deriving Repr, DecidableEq

structure Defect where
  debt : Key
  circumstance : Reason
  deriving Repr, DecidableEq

def established (l : Loan) : Reason → Bool
  | .absent => l.obligationToSecure && l.securityNotProvided
  | .lost => l.lost && !l.lenderResponsible
  | .worse => l.worse && !l.lenderResponsible

def earlier (l : Loan) (m : Item Call) (r : Item Defect) (cut : Moment) :=
  invoked l m cut && m.uid != r.uid && r.deal == m.deal && r.what.debt == m.what.key &&
  established l r.what.circumstance && r.time.earlier m.time

theorem atCall (l : Loan) (m : Item Call) (r : Item Defect) (cut : Moment) :
    earlier l m r cut=true ↔ Can l ∧ Directed l.terms.claim m ∧ m.time.earlier l.due=true ∧
    m.time.through cut=true ∧ m.uid≠r.uid ∧ r.deal=m.deal ∧ r.what.debt=m.what.key ∧
    established l r.what.circumstance=true ∧ r.time.earlier m.time=true := by
  simp [earlier,invoked_iff,and_assoc]

theorem before :
    earlier exampleLoan (sent 7 3 10 none) ⟨11,2,⟨3,0⟩,⟨7,.lost⟩⟩ ⟨4,1⟩=true ∧
    earlier exampleLoan (sent 7 3 10 none) ⟨11,2,⟨3,2⟩,⟨7,.lost⟩⟩ ⟨4,1⟩=false ∧
    earlier exampleLoan (sent 7 3 10 none) ⟨11,2,⟨3,0⟩,⟨7,.worse⟩⟩ ⟨4,1⟩=false := by decide

end Dogma.Accelerate

namespace Dogma.OutsideRole
open Replacement Revision



def denominated (e : Entry) (unit : Option Nat) (v : Reading) :=
  if unit.any (fun k => e.facts.bond.object == Object.money k) then
    (answer e v Integrated.strict).2
  else none

theorem currency (e : Entry) (unit : Option Nat) (v : Reading) (z) :
    denominated e unit v=some z ↔
      (∃ k, unit=some k ∧ e.facts.bond.object=.money k) ∧
      (answer e v Integrated.strict).2=some z := by
  have h (p : Bool) {α : Type} (a : Option α) (x : α) :
      (if p then a else none)=some x ↔ p=true ∧ a=some x := by cases p <;> simp
  unfold denominated
  rw [h]
  cases unit <;> simp [Option.any]

theorem noGuess :
    (denominated (entry independent) (some 1) .explanation).isSome=true ∧
    (denominated (entry independent) none .explanation).isSome=false ∧
    (denominated (entry independent) (some 2) .explanation).isSome=false := by
  repeat' first | apply And.intro | rfl

end Dogma.OutsideRole
