import Dogma.AstreinteBook
import Dogma.ResaleChoice


set_option autoImplicit false
namespace Dogma.Injury.Resale.After
open Redress Nature
open Chattel.Trials (a f req breach)

open Nature.Choice.Act
open Nature.Trials (reading)

def bench := {f with cut:=Moment.mk 9 4}
def court := Chattel.order .direct .impossible bench [a] a .debtor (req a)
def request (asked : Bool) : Option Motion :=
  if asked then some ⟨22,6,6,⟨9,2⟩⟩ else none

def issue (asked : Bool) : Nature.Choice.Case :=
  ⟨(req a).suit,22,bench.cut,court.isSome,request asked,.creditor 6,1,10,.perDay⟩

def setting (asked : Bool) : Nature.Choice.File :=
  ⟨issue asked,⟨.perDay,1,10,10⟩,fun _ n => ⟨true,decide (n≤11),true⟩⟩

def deadline := Moment.mk 10 2
def today := Fault.Trials.day 12
def index : Moment := ⟨11,0⟩
def hand (t : Moment) : Item Delivery := {delivered with time:=t}
def deal (b : Bond) (t : Moment) := {Choice.relay b with time:=t}

structure History where
  second : Bond
  arrival : Moment
  relay : Moment
  stock : Nat
  canUseStock : Bool
  causal : Bool
  liable : Bool
  deriving Repr, DecidableEq

def record (h : History) (asked : Bool) (n : Nat) : Record :=
  ⟨setting asked,n,some ⟨9,5⟩,some ⟨hand h.arrival,.voluntary⟩,some ⟨10,0⟩⟩



def timelyAfter (t : Moment) := (Moment.mk t.day (t.pos+1)).through deadline
def missed (h : History) :=
  deadline.earlier h.relay && !timelyAfter h.arrival &&
  !(h.canUseStock && decide (0<h.stock)) && timelyAfter (Fault.Trials.day 10) && h.causal



def prompt (h : History) := h.relay==Moment.mk h.arrival.day (h.arrival.pos+1)

def data (h : History) :=
  covered h.second && h.second.key != 22 &&
    a.debt.direct (hand h.arrival) && h.second.direct (deal h.second h.relay) &&
    bench.cut.earlier h.arrival && h.arrival.earlier h.relay && h.relay.earlier today && prompt h

def ProperChain (h : History) :=
  covered h.second=true ∧ h.second.key≠22 ∧ Qualifies a.debt (hand h.arrival) ∧
    Qualifies h.second (deal h.second h.relay) ∧
    bench.cut.earlier h.arrival=true ∧ h.arrival.earlier h.relay=true ∧ h.relay.earlier today=true ∧
    h.relay=⟨h.arrival.day,h.arrival.pos+1⟩

theorem facts (h) : data h=true ↔ ProperChain h := by simp [data,ProperChain,prompt,direct_iff,and_assoc]

theorem fail (h) : missed h=true ↔
    deadline.earlier h.relay=true ∧ (Fault.Trials.day 10).earlier h.arrival=true ∧
    (Moment.mk h.arrival.day (h.arrival.pos+1)).through deadline=false ∧
    (h.canUseStock=true → h.stock=0) ∧ h.causal=true := by
  have u : timelyAfter (Fault.Trials.day 10)=true := rfl
  have delay : timelyAfter h.arrival=false → (Fault.Trials.day 10).earlier h.arrival=true := by
    intro g
    have p : ¬timelyAfter h.arrival=true := by simp [g]
    simp only [timelyAfter,Moment.through_iff,Fault.Trials.day,deadline] at p
    simp only [Moment.before_iff,Fault.Trials.day];omega
  cases z : timelyAfter h.arrival with
  | true => simp [missed,←show timelyAfter h.arrival=(Moment.mk h.arrival.day (h.arrival.pos+1)).through deadline from rfl,z]
  | false =>
    have i := delay z
    cases a : h.canUseStock <;> simp [missed,i,z,u,a,and_assoc] <;>
      simp only [timelyAfter] at z <;> simp [z]

def history (h : History) : Forfeit.History :=
  let b := h.second
  let title := {Forfeit.Trials.rent b with chosen:=⟨.contract,⟨5,0,none⟩⟩}
  let cal : Delay.Calendar := ⟨b,deadline,[(⟨0,1⟩,h.relay)],[]⟩
  let k := Forfeit.daily cal {Fault.Trials.file false Fault.Trials.no Fault.Trials.no 12 with
    wrongful:=⟨index,.yes⟩} index
  ⟨title,11,today,.business,.text,fun _ => k⟩

def branch (h : History) : Forfeit.Choice := fun d => ((history h).day d).late
def assessed (h : History) := Forfeit.bill (history h) (branch h) 1
def damages (h : History) (n : Nat) : Loss :=
  ⟨43,4,6,6,2,index,missed h,1,n⟩

def seller (h : History) (n : Nat) :=
  Forfeit.debt (history h).title 17 n

def allocated (h : History) (n : Nat) (xs : Cash) :=
  Dogma.balance (seller h n) today xs

def payments (h : History) (xs : Cash) :=
  Trace.ordered ((hand h.arrival)::(deal h.second h.relay)::xs) &&
    xs.all (fun e => index.through e.time && e.time.through today && e.uid != 22 &&
      ((seller h 5).direct e || (newDuty breach (damages h 5)).direct e ||
       (duty (record h true 11) today).direct e))

def claim (h : History) (xs : Cash) : Option (Account × Option Nat) := do
  if !(data h && payments h xs) then none else
    let a ← assessed h
    if a%10000 != 0 then none else
      let n := a/10000
      let y := allocated h n xs
      let l := damages h (y.credited+y.openAmount)
      some (y,Redress.demand breach today l h.liable xs)

theorem exposure (h n xs) : (allocated h n xs).credited+(allocated h n xs).openAmount=n := by
  simp [allocated,Dogma.balance,settle,seller,Forfeit.debt]
  omega

theorem liability (h xs z v) : claim h xs=some (z,v) ↔
    ProperChain h ∧ payments h xs=true ∧
      ∃ a,assessed h=some a ∧ a%10000=0 ∧ z=allocated h (a/10000) xs ∧
        Redress.demand breach today (damages h (a/10000)) h.liable xs=v := by
  cases i : data h <;> cases j : payments h xs <;>
    simp [claim,←facts,i,j,bind,Option.bind]
  cases k : assessed h with
  | none => simp [k]
  | some b =>
    by_cases p : b%10000=0 <;> simp [k,p,exposure]
    exact fun _ => eq_comm

def together (h : History) (asked : Bool) (n : Nat) (xs : Cash) := do
  let a ← statement reading .principles (record h asked n) today xs
  let z ← claim h xs
  some (a,z)

theorem both (h asked n xs a z) : together h asked n xs=some (a,z) ↔
    statement reading .principles (record h asked n) today xs=some a ∧ claim h xs=some z := by
  cases e : statement reading .principles (record h asked n) today xs <;>
    cases g : claim h xs <;> simp [together,e,g,bind,Option.bind,and_assoc]

end Dogma.Injury.Resale.After
