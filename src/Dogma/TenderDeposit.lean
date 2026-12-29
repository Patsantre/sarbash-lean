import Dogma.Parties
import Dogma.Neighbour



set_option autoImplicit false
namespace Dogma.Deposit
open Parties Foreign

structure Obstruction where
  absent : Bool := false
  agentPresent : Bool := false
  incapacitated : Bool := false
  represented : Bool := false
  apparent : Bool := false
  evasion : Bool := false
  otherDelay : Bool := false
  prevents : Bool := false
  deriving DecidableEq, Repr

def hinders (o : Obstruction) :=
  o.prevents && ((o.absent && !o.agentPresent) ||
    (o.incapacitated && !o.represented) || o.apparent || o.evasion || o.otherDelay)

def Blocked (o : Obstruction) :=
  o.prevents = true ∧
    (o.absent = true ∧ o.agentPresent = false ∨
     o.incapacitated = true ∧ o.represented = false ∨
     o.apparent = true ∨ o.evasion = true ∨ o.otherDelay = true)

theorem hinders_iff (o : Obstruction) : hinders o = true ↔ Blocked o := by
  simp [hinders,Blocked,or_assoc]

def usable (a : Asset) (r : Receiver) (courtRule : Bool) :=
  a != .other && (r == .notary || courtRule)

def common (a : Asset) (r : Receiver) (courtRule : Bool) (o : Obstruction) :=
  usable a r courtRule && hinders o

def Available (a : Asset) (r : Receiver) (courtRule : Bool) :=
  (a = .cash ∨ a = .securities) ∧ (r = .court → courtRule = true)

theorem usable_iff (a : Asset) (r : Receiver) (k : Bool) :
    usable a r k = true ↔ Available a r k := by
  cases a <;> cases r <;> simp [usable,Available]

theorem common_iff (a : Asset) (r : Receiver) (k : Bool) (o : Obstruction) :
    common a r k o = true ↔ Available a r k ∧ Blocked o := by
  simp [common,usable_iff,hinders_iff]

def disputing (d : Dispute) : Obstruction :=
  {apparent:=d.first != d.second && d.evident,prevents:=d.obstructs}

theorem first_chapter (d : Dispute) (r : Receiver) :
    common d.subject r d.courtRule (disputing d) = Parties.deposit d r := by
  rw [Bool.eq_iff_iff,common_iff,dispute_iff]
  simp [disputing,Blocked,Available,and_assoc,and_comm,and_left_comm]

def asset (b : Bond) (security : Option Key) :=
  match b.object with
  | .money _ => Asset.cash
  | .right k => if security == some k then Asset.securities else Asset.other
  | _ => Asset.other

inductive Reach where
  | byObstruction
  | literalLoose
  | analogousCourt
  deriving Repr, DecidableEq

structure Inquiry where
  t : Tender
  obstacle : Obstruction
  security : Option Key
  receiver : Receiver
  byLaw : Bool
  agreed : Bool
  deriving Repr, DecidableEq

def requiredOfDebtor (i : Inquiry) :=
  i.agreed && i.receiver == .notary && asset i.t.frame.principal i.security != .other

def may (r : Reach) (v : Foreign.Reading) (i : Inquiry) :=
  must v i.t && usable (asset i.t.frame.principal i.security) i.receiver i.byLaw &&
    (i.receiver == .notary || r == .analogousCourt) &&
    (r == .literalLoose || hinders i.obstacle)

theorem access_iff (r : Reach) (v : Foreign.Reading) (i : Inquiry) :
    may r v i = true ↔ Proper i.t ∧ (∃ c, Cause v i.t c) ∧
      Available (asset i.t.frame.principal i.security) i.receiver i.byLaw ∧
      (i.receiver = .notary ∨ r = .analogousCourt) ∧
      (r = .literalLoose ∨ Blocked i.obstacle) := by
  simp [may,required_iff,usable_iff,hinders_iff,and_assoc]

def sample : Inquiry := ⟨sale 9,{absent:=true,prevents:=true},none,.notary,false,false⟩

theorem paths :
    may .byObstruction .listed sample = true ∧
    may .byObstruction .listed {sample with obstacle:={}} = false ∧
    may .literalLoose .listed {sample with obstacle:={}} = true ∧
    may .byObstruction .listed {sample with obstacle:={absent:=true,agentPresent:=true,prevents:=true}} = false ∧
    may .byObstruction .listed {sample with t:=sale 8} = false ∧
    may .byObstruction .listed {sample with receiver:=.court,byLaw:=true} = false ∧
    may .analogousCourt .listed {sample with receiver:=.court,byLaw:=true} = true ∧
    may .analogousCourt .listed {sample with receiver:=.court} = false ∧
    requiredOfDebtor {sample with obstacle:={},agreed:=true} = true ∧
    may .byObstruction .listed {sample with obstacle:={},agreed:=true} = false := by decide

theorem obstacles :
    hinders {incapacitated:=true,prevents:=true} = true ∧
    hinders {incapacitated:=true,represented:=true,prevents:=true} = false ∧
    hinders {apparent:=true,prevents:=false} = false ∧
    hinders {evasion:=true,prevents:=true} = true ∧
    hinders {otherDelay:=true,prevents:=true} = true ∧
    asset {sample.t.frame.principal with object:=.right 6} (some 6) = .securities ∧
    asset {sample.t.frame.principal with object:=.right 6} (some 7) = .other ∧
    asset {sample.t.frame.principal with object:=.thing 6} (some 6) = .other := by decide
end Dogma.Deposit
