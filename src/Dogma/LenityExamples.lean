import Dogma.LenityTrials
import Dogma.Forgiveness
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Forfeit.Court.Book
open Redress
open Redress.Fault.Trials (day file no)

def purchase := Cases.part
def onward : Bond := {purchase with key:=17,deal:=12,debtor:=3,creditor:=8}
def ship (t : Moment) : Item Delivery := ⟨21,4,t,⟨7,2,3,purchase.object,1⟩⟩
def warehouse (needed : Bool) : DefaultTime.Block :=
  ⟨17,12,8,3,day 5,some (day 6),.omission .terms needed⟩
def caseAt (time : Moment) (stock needed : Bool) : DefaultTime.Case :=
  ⟨onward,[],day 5,[],[warehouse needed],
    stock || decide (0<volume purchase (day 5) [ship time]),true⟩
def halted (time : Moment) (stock needed : Bool) :=
  Cooperate.interval true (caseAt time stock needed) (warehouse needed) ⟨0,1⟩ (day 6)

def first (time : Moment) : Delay.Calendar := ⟨purchase,day 4,[(⟨0,1⟩,time)],[]⟩
def second (time : Moment) (stock needed : Bool) : Delay.Calendar :=
  ⟨onward,day 4,[],(halted time stock needed).toList⟩
def penalty (c : Delay.Calendar) :=
  let k := {Forfeit.Trials.rent c.debt with chosen:=⟨.contract,⟨10,0,none⟩⟩}
  let h : History := ⟨k,5,day 6,.business,.text,fun d =>
    daily c {file false no no 6 with wrongful:=⟨day d,.yes⟩} (day d)⟩
  let choose := fun d => status .business .text k (h.day d) h.observe==Evidence.yes
  (bill h choose 1).map (· / 10000)

def mirror (time stock needed) (independentHarm : Nat) := do
  let p ← penalty (first time)
  let q ← penalty (second time stock needed)
  return (p,q,q+independentHarm)

theorem stock_iff (time stock needed) :
    (halted time stock needed).isSome=true ↔
      (stock=true ∨ time.through (day 5)=true) ∧ needed=true := by
  cases e : time.through (day 5) <;> cases stock <;> cases needed <;>
    simp [halted,caseAt,volume,ship,e] <;> rfl


theorem dated :
    let c := first (day 6)
    let k := {Forfeit.Trials.rent c.debt with chosen:=⟨.contract,⟨10,0,none⟩⟩}
    let t := day 5
    let inspect := fun s => status .business .text k
      (daily c {file false no no 6 with wrongful:=⟨day s,.yes⟩} t) (day 6)
    inspect 4=.conflict ∧ inspect 5=.yes ∧ inspect 6=.yes ∧ inspect 7=.unknown := by
  intro c k t inspect
  repeat' first | apply And.intro | rfl

theorem resale :
    purchase.creditor=onward.debtor ∧ purchase.object=onward.object ∧
    mirror (day 6) true true 0=some (10,0,0) ∧
    mirror (day 6) false true 0=some (10,10,10) ∧
    mirror (day 6) true false 0=some (10,10,10) ∧
    mirror (day 6) true true 4=some (10,0,4) ∧
    mirror (day 4) false true 0=some (0,0,0) ∧
    mirror (day 5) false true 0=some (0,0,0) := by
  repeat' first | apply And.intro | rfl



def saved (amount lost : Nat) (due crash offered : Moment)
    (exposed acceptsAlternative : Bool) :=
  if exposed && acceptsAlternative && due.earlier crash && crash.earlier offered
  then min amount lost else 0
theorem bank (n l d c a x y) :
    0<saved n l d c a x y ↔ x=true ∧ y=true ∧ d.earlier c=true ∧
       c.earlier a=true ∧ 0<n ∧ 0<l := by
  unfold saved
  split <;> simp_all [and_assoc] <;> omega

def fee (r : Nat) := Dogma.Interest.accrue (fun _ => some 100) (fun _ => some r) 5 3
theorem forecast :
    fee 2=some 600 ∧ fee 1=some 300 ∧ fee 3=some 900 ∧
    saved 100 80 (day 4) (day 5) (day 6) true true=80 ∧
    saved 100 80 (day 4) (day 5) (day 5) true true=0 ∧
    saved 100 80 (day 4) (day 5) (day 6) false true=0 ∧
    (balance (Forfeit.Trials.money 100) (day 6) []).openAmount=100 := by
  repeat' first | apply And.intro | rfl

structure PartialNotice where
  title : Bond
  amount : Nat
  paper : Forgiveness.File
  deriving DecidableEq, Repr

def release (b : Bond) (start : Moment) (part : Nat) (f : PartialNotice) (cut : Moment) :=
  if b == f.title && part == f.amount && start.earlier f.paper.message.time &&
      decide (0<part ∧ part≤b.units) then
    match Forgiveness.review {b with units:=part} f.paper cut with
    | some (.discharged _) => some (b.units-part)
    | _ => none
  else none

theorem released (b s part f cut n) :
    release b s part f cut=some n ↔
      b=f.title ∧ part=f.amount ∧ s.earlier f.paper.message.time=true ∧ 0<part ∧ part≤b.units ∧
      (∃ t, Forgiveness.Effective {b with units:=part} f.paper cut t) ∧ b.units-part=n := by
  simp only [← Forgiveness.review_iff]
  unfold release
  cases h : Forgiveness.review {b with units:=part} f.paper cut with
  | none => simp
  | some y => cases y <;> simp [and_assoc]

theorem fixedPart (b s f cut x y n m)
    (h : release b s x f cut=some n) (v : release b s y f cut=some m) : x=y ∧ n=m := by
  have a := ((released ..).mp h).2.1
  have d := ((released ..).mp v).2.1
  have same := a.trans d.symm
  rw [same] at h
  exact ⟨same,Option.some.inj (h.symm.trans v)⟩

def paper : Forgiveness.File :=
  ⟨⟨42,4,day 4,⟨8,3,2,false⟩⟩,some (day 5),day 7,[]⟩
def actualFee := debt Forfeit.Trials.title 8 30
def msg : PartialNotice := ⟨actualFee,10,paper⟩
theorem later :
    release actualFee (day 3) 10 msg (day 8)=some 20 ∧
    release actualFee (day 3) 20 msg (day 8)=none ∧
    release actualFee (day 3) 20 {msg with amount:=20} (day 8)=some 10 ∧
    release {actualFee with units:=31} (day 3) 10 msg (day 8)=none ∧
    release actualFee (day 4) 10 msg (day 8)=none ∧
    release actualFee (day 3) 31 {msg with amount:=31} (day 8)=none ∧
    release actualFee (day 3) 10 msg (day 7)=none ∧
    release actualFee (day 3) 10 {msg with paper:={paper with mailed:=[⟨43,4,day 7,⟨42,2,3⟩⟩]}} (day 8)=none ∧
    release actualFee (day 3) 10 {msg with paper:={paper with message:={paper.message with what:=⟨7,3,2,false⟩}}} (day 8)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Court.Book
