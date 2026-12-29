import Dogma.FaultIntent
import Dogma.FaultBurden
import Dogma.Verification
set_option autoImplicit false
namespace Dogma.Redress.WrongPay
open Recipient



structure Story where
  receiver : Recipient.File
  payment : Item Delivery
  later : List (Item Delivery)
  fault : Fault.File
  harm : Loss
  deriving DecidableEq, Repr

def ledger (v : Reading) (s : Story) (t : Moment) :=
  routed v s.receiver s.payment s.later t

def historical (v : Reading) (s : Story) (t : Moment) : Option Bond := do
  let b := s.receiver.bond
  let m := s.fault.breach.event
  let a ← ledger v s m
  if Fault.attributed s.fault && s.fault.breach.debt==b && s.fault.breach.kind==Breach.missing && s.payment.time.through m &&
      m.through t && decide (0<a.openAmount) then Fault.award .business .text s.fault t s.harm
  else none

theorem past (v s t z) :
    historical v s t=some z ↔
      ∃ a, Accounted v s.receiver s.payment s.later s.fault.breach.event a ∧
      Fault.attributed s.fault=true ∧ s.fault.breach.debt=s.receiver.bond ∧ s.fault.breach.kind=.missing ∧
      s.payment.time.through s.fault.breach.event=true ∧ s.fault.breach.event.through t=true ∧
      0<a.openAmount ∧ Fault.liable (Fault.resolve .business .text s.fault t)=.yes ∧
      Interest s.fault.breach t s.harm ∧ s.harm.id≠s.fault.breach.debt.key ∧
      newDuty s.fault.breach s.harm=z := by
  have law (b : Bool) (x : Option Bond) : (if b then x else none)=some z ↔ b=true ∧ x=some z := by
    cases b <;> simp
  simp only [historical,ledger,bind,Option.bind_eq_some,law,routed_iff,Fault.attach]
  simp [and_assoc]



def claim (v : Reading) (s : Story) (t : Moment) :=
  (ledger v s t).bind (fun _ => historical v s t)

theorem compensation (v s t z) : claim v s t=some z ↔
    (∃ a, Accounted v s.receiver s.payment s.later t a) ∧
      historical v s t=some z := by
  simp only [claim,ledger,Option.bind_eq_some,routed_iff]
  constructor
  · rintro ⟨a,h,g⟩; exact ⟨⟨a,h⟩,g⟩
  · rintro ⟨⟨a,h⟩,g⟩; exact ⟨a,h,g⟩

def principal (v s t) := (ledger v s t).bind (Verification.stillOwed s.receiver.bond)
theorem debt_iff (v s t d) : principal v s t=some d ↔
    ∃ a, Accounted v s.receiver s.payment s.later t a ∧ 0<a.openAmount ∧
      d=⟨s.receiver.bond.creditor,s.receiver.bond.debtor,s.receiver.bond.conduct,
        s.receiver.bond.object,a.openAmount⟩ := by
  simp only [principal,ledger,Option.bind_eq_some,routed_iff,Verification.remains]

open Fault.Trials
def sent (status : Capacity) (d : Fault.Finding) : Story :=
  ⟨agency 99 status,paid 99,remits 99,
   {file false d d 8 with breach:=⟨debt,⟨5,0⟩,.missing⟩,wrongful:=⟨⟨5,0⟩,.yes⟩},⟨77,3,7,20,10,⟨6,0⟩,true,1,9⟩⟩
def confirmed : Story :=
  let s := sent .forged no
  {s with fault:={s.fault with grade:=some (⟨6,0⟩,.simple)}}

def report (s t) :=
  ((ledger .author s t).map Account.openAmount,(claim .author s t).map Bond.units)
theorem findingDate (s d) :
    (sent s d).fault.wrongful.atTime = (sent s d).fault.breach.event := rfl

theorem results :
    report (sent .forged no) ⟨5,1⟩=(some 100,none) ∧
    report (sent .forged no) ⟨6,2⟩=(some 70,none) ∧
    report confirmed ⟨6,2⟩=(some 70,some 9) ∧
    Fault.resolve .business .text (sent .forged no).fault ⟨6,2⟩=.pending ∧
    Fault.resolve .business .text confirmed.fault ⟨6,2⟩=.culpable ∧
    Fault.resolve .business .text (sent .forged no).fault ⟨8,2⟩=.burden ∧
    report (sent .forged yes) ⟨6,2⟩=(some 70,none) ∧
    report (sent .forged no) ⟨8,2⟩=(some 0,some 9) ∧
    principal .author (sent .forged no) ⟨6,2⟩=some ⟨20,10,.doAct,.money 1,70⟩ ∧
    principal .author (sent .forged no) ⟨8,2⟩=none ∧
    report (sent .valid no) ⟨6,2⟩=(some 0,none) ∧
    report {sent .forged no with harm:={(sent .forged no).harm with linked:=false}} ⟨8,2⟩=(some 0,none) := by
  repeat' first | apply And.intro | rfl
def tooMuch : Story := {confirmed with
  later:=[⟨72,3,⟨6,1⟩,⟨71,99,20,.money 1,101⟩⟩]}

theorem rejectOver :
    report tooMuch ⟨6,2⟩=(none,none) ∧
    (historical .author tooMuch ⟨6,2⟩).map Bond.units=some 9 := by
  exact ⟨rfl,rfl⟩


def burdenAt (v : Reading) (s : Story) (t : Moment) := do
  let m := s.fault.breach.event
  let _ ← ledger v s t
  let a ← ledger v s m
  if s.fault.breach.debt==s.receiver.bond && s.fault.breach.kind==Breach.missing &&
      s.payment.time.through m && m.through t && decide (0<a.openAmount)
    then Fault.observedBearer .business s.fault t
    else none

theorem reported_iff (v s t z) :
    burdenAt v s t=some z ↔
      ∃ b, Accounted v s.receiver s.payment s.later t b ∧
      ∃ a, Accounted v s.receiver s.payment s.later s.fault.breach.event a ∧
      s.fault.breach.debt=s.receiver.bond ∧ s.fault.breach.kind=.missing ∧
      s.payment.time.through s.fault.breach.event=true ∧ s.fault.breach.event.through t=true ∧
      0<a.openAmount ∧ Fault.observedBearer .business s.fault t=some z := by
  have law (b : Bool) (x : Option _) : (if b then x else none)=some z ↔ b=true ∧ x=some z := by
    cases b <;> simp
  simp only [burdenAt,ledger,bind,Option.bind_eq_some,law,routed_iff]
  simp [and_assoc]

def earlyFinding : Story :=
  let s := sent .forged no
  {s with fault:={s.fault with wrongful:=⟨⟨4,0⟩,.yes⟩}}

theorem beforeClose :
    let t : Moment := ⟨8,2⟩
    burdenAt .author (sent .valid no) t=none ∧
    burdenAt .author (sent .forged no) t=some (10,⟨5,0⟩) ∧
    (claim .author (sent .forged no) t).map Bond.units=some 9 ∧
    burdenAt .author earlyFinding t=none ∧ claim .author earlyFinding t=none ∧
    burdenAt .author tooMuch ⟨6,2⟩=none := by
  intro t; repeat' first | apply And.intro | rfl
end Dogma.Redress.WrongPay
