import Dogma.AccidentalWire
import Dogma.TransactionEvent
import Dogma.InjuryTitle
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Gain.Accident
open Origin One.Injury




structure Reference where
  event : Key
  deal : Deal
  date : Moment
  source : Key
  thoughtDue : Option Key
  loser : Person
  receiver : Person
  object : Object
  deriving Repr, DecidableEq

def citation (z : Shift) : Reference :=
  ⟨z.event,z.deal,z.time,z.causeId,z.thoughtDue,z.fromOwner,z.beneficiary,z.asset⟩



structure Incident where
  actor : Person
  harm : Evidence
  caused : Evidence
  wrongful : Evidence
  deriving Repr, DecidableEq

def known (e : Evidence) := e == .yes || e == .no

def resolved (i : Incident) := known i.harm && known i.caused && known i.wrongful



def affected (z : Shift) : Key :=
  match z.asset with
  | .thing n => n
  | _ => z.event

def event (z : Shift) (i : Incident) : Item One.Injury.Event :=
  ⟨z.event,z.deal,z.time,⟨.property (affected z),z.fromOwner,i.actor,i.harm==.yes,
    i.caused==.yes,i.wrongful==.yes⟩⟩

def position (z : Shift) : Site := ⟨.property (affected z),z.fromOwner,z.time⟩

theorem competition (z i) :
    (∃ u, Title.arise (event z i) (position z) z.time=some u) ↔
      i.harm=.yes ∧ i.caused=.yes ∧ i.wrongful=.yes ∧ i.actor≠z.fromOwner := by
  rw [Title.exists_iff]
  simp [Title.Delict,event,position,Moment.through_iff]

inductive Data where
  | instrument (record : TransactionEvent.Record)
  | loss (incident : Incident)
  | otherLaw (inForce : Evidence)

structure Alternative where
  linked : Reference
  data : Data

inductive Finding where
  | different | inconsistent | uncertain | agreement | declaration
  | delict | anotherGround | excluded
  deriving Repr, DecidableEq

def underlying (r : TransactionEvent.Record) : Effect → Option Bond
  | .established b | .altered b => some b
  | .ended =>
    match r with
    | .meetingOf _ _ original _ => original
    | .declaration _ w _ _ => w.original

def sameSubject (z : Shift) (b : Bond) :=
  b.deal == z.deal && b.debtor == z.fromOwner && b.creditor == z.beneficiary &&
    b.object == z.asset && (z.thoughtDue==none || z.thoughtDue==some b.key)

def Connected (z : Shift) (r : TransactionEvent.Record) (e : Effect) :=
  ∃ b, underlying r e=some b ∧ b.deal=z.deal ∧ b.debtor=z.fromOwner ∧
    b.creditor=z.beneficiary ∧ b.object=z.asset ∧
    (z.thoughtDue=none ∨ z.thoughtDue=some b.key)

theorem connected_iff (z r e) :
    (underlying r e).any (sameSubject z)=true ↔ Connected z r e := by
  unfold Connected
  cases underlying r e <;> simp [Option.any,sameSubject,and_assoc]

def qualify (z : Shift) : Data → Finding
  | .instrument r =>
    match TransactionEvent.examine r with
    | none => .uncertain
    | some (c,e) =>
      if (underlying r e).any (sameSubject z) then
        if c.kind=.agreement then .agreement else .declaration
      else .inconsistent
  | .loss i =>
    if i.harm=.conflict ∨ i.caused=.conflict ∨ i.wrongful=.conflict then .inconsistent
    else if resolved i then
      if (Title.arise (event z i) (position z) z.time).isSome then .delict else .excluded
    else .uncertain
  | .otherLaw e =>
    match e with
    | .yes => .anotherGround
    | .no => .excluded
    | .unknown => .uncertain
    | .conflict => .inconsistent

def assess (z : Shift) (a : Alternative) :=
  if a.linked.event≠z.event then Finding.different
  else if a.linked=citation z then qualify z a.data else .inconsistent

def innocent : Finding → Bool
  | .different | .excluded => true
  | _ => false

theorem transaction_iff (z r) :
    (qualify z (.instrument r)=.agreement ∨ qualify z (.instrument r)=.declaration) ↔
    ∃ c e, TransactionEvent.Authorized r c e ∧ Connected z r e ∧
      (catalog .explanation c=some .agreement ∨ catalog .explanation c=some .unilateral) := by
  constructor
  · intro h
    unfold qualify at h
    cases k : TransactionEvent.examine r with
    | none => simp [k] at h
    | some pair =>
      obtain ⟨c,e⟩ := pair
      have related : Connected z r e := by
        apply Classical.byContradiction
        intro bad
        have n := mt (connected_iff z r e).mp bad
        simp [k,n] at h
      exact ⟨c,e,(TransactionEvent.effects ..).mp k,related,
        (TransactionEvent.recognized ..).mp (TransactionEvent.belongs _ _ _ k).1⟩
  · rintro ⟨c,e,y,link,_⟩
    have k := (TransactionEvent.effects ..).mpr y
    simp only [qualify,k,if_pos ((connected_iff z r e).mpr link)]
    split <;> simp

theorem delict_iff (z i) : qualify z (.loss i)=.delict ↔
    i.harm=.yes ∧ i.caused=.yes ∧ i.wrongful=.yes ∧ i.actor≠z.fromOwner := by
  have k : (Title.arise (event z i) (position z) z.time).isSome=true ↔
      i.harm=.yes ∧ i.caused=.yes ∧ i.wrongful=.yes ∧ i.actor≠z.fromOwner := by
    rw [← competition]
    cases Title.arise (event z i) (position z) z.time <;> simp
  constructor
  · simp only [qualify]
    split
    · intro h;contradiction
    split
    · split
      · rename_i y;exact fun _ => k.mp y
      · intro h;contradiction
    · intro h;contradiction
  · intro h
    have r := k.mpr h
    simp [qualify,r,resolved,known,h.1,h.2.1,h.2.2.1]

def NoRival (z : Shift) : Data → Prop
  | .instrument _ => False
  | .loss i => resolved i=true ∧ ¬Title.Delict (event z i) (position z) z.time
  | .otherLaw e => e=.no

theorem clear (z d) : innocent (qualify z d)=true ↔ NoRival z d := by
  cases d with
  | instrument r =>
    simp only [NoRival,qualify]
    cases TransactionEvent.examine r with
    | none => simp [innocent]
    | some x =>
      obtain ⟨c,e⟩ := x
      by_cases h : (underlying r e).any (sameSubject z)=true <;>
        by_cases k : c.kind=.agreement <;> simp [h,k,innocent]
  | otherLaw e => cases e <;> simp [qualify,innocent,NoRival]
  | loss i =>
    simp only [NoRival,← Title.exists_iff,competition]
    by_cases h : i.harm=.conflict ∨ i.caused=.conflict ∨ i.wrongful=.conflict
    · rcases h with y|y|y <;> simp [qualify,y,innocent,resolved,known]
    simp only [qualify,if_neg h]
    by_cases r : resolved i=true
    · simp only [if_pos r,true_and,← competition]
      cases Title.arise (event z i) (position z) z.time <;> simp [innocent,r]
    · simp [r,innocent]

def Separate (z : Shift) (a : Alternative) :=
  a.linked.event≠z.event ∨ (a.linked=citation z ∧ NoRival z a.data)

theorem separate (z a) : innocent (assess z a)=true ↔ Separate z a := by
  by_cases h : a.linked.event≠z.event
  · simp [assess,h,innocent,Separate]
  by_cases k : a.linked=citation z
  · rw [assess,if_neg h,if_pos k,clear]
    exact ⟨fun m => Or.inr ⟨k,m⟩,fun x => (x.resolve_left h).2⟩
  · simp [assess,h,k,Separate,innocent]

end Dogma.Gain.Accident
