import Dogma.CounterLoss

set_option autoImplicit false
namespace Dogma.Exchange




theorem shared (f : Deposit.File) (xs : Deposit.Tape) (s : Deposit.Sale) (t : Moment)
    (a : Case) (h : Linked a.p) (second : a.p.second = f.debt)
    (order : Deposit.sameSale f s=true) (u : a.due = s.deadline)
    (records : Trace.Admissible a.xs) (first : 0 < a.p.first.units) (pricePos : 0 < f.debt.units)
    (own : Received a.p.second t a.xs 0)
    (rule : (decide (ceiling a.law.abandon a.p.second.units < a.p.second.units)) = s.excluded)
    (received : (volume a.p.first t a.xs != 0) = Deposit.has (Deposit.part xs t) (.title s.land)) :
    available a f.debt.debtor .abandon t false = Deposit.defaultRight f xs s t := by
  have pos : 0 < a.p.second.units := second.symm ▸ pricePos
  have d : f.debt.debtor = a.p.second.debtor := by rw [second]
  simp only [available,Deposit.defaultRight,cap,rule,(pair_iff _).mpr h,
    (Trace.ordered_iff _).mpr records,order,u,received,d,(received_iff _ _ _ _).mpr own]
  simp [first,pos]

namespace Trials
def cutoff : Moment := ⟨2,1⟩
def due : Moment := ⟨1,9⟩
def ordinary : Case := ⟨postpay 4 10,due,[],{}⟩
def pre := {ordinary with p:=advance 4 10}
def ban : Limits := {mandatory:=some 0,agreed:=some 40}
def limited := {ordinary with law:={abandon:=ban}}

def chosen (r : Remedy) : Choice := ⟨r,⟨9,7,⟨2,1⟩,⟨1,0,8⟩⟩⟩
theorem first_risk :
    available ordinary 1 .suspend cutoff false = true ∧ available ordinary 1 .abandon cutoff false = true ∧
    available pre 1 .suspend cutoff false = false ∧ available pre 1 .abandon cutoff false = false ∧
    available pre 0 .suspend cutoff false = true ∧ available ordinary 1 .abandon due false = false ∧
    available limited 1 .abandon cutoff false = false ∧ available limited 1 .suspend cutoff false = true ∧
    available {ordinary with xs:=[sent (price 40) 40 4 due]} 1 .suspend cutoff false = false ∧
    change ordinary none cutoff false = .unchanged ∧
    change ordinary (some (chosen .suspend)) cutoff false = .reserved ∧
    change ordinary (some (chosen .abandon)) cutoff false = .dissolved ∧
    change ordinary (some (chosen .abandon)) ⟨2,0⟩ false = .unchanged := by decide

def accident : Accident := ⟨true,true,true,true,true⟩
def project : Case := ⟨⟨{goods 1 with object:=.work 19},price 40,true⟩,⟨10,0⟩,[],{}⟩
def science (x : Accident) (who : Nat) := available project who .abandon cutoff (apparent x)
theorem known :
    science accident 1 = true ∧ science accident 0 = false ∧
    science {accident with notReplaceableInTime:=false} 1 = false ∧
    science {accident with knownToCustomer:=false} 1 = false ∧
    science {accident with feared:=false} 1 = true ∧
    available project 1 .abandon ⟨11,0⟩ false = true := by decide

def loss : Harm := ⟨55,7,7,1,0,10,0,true,⟨2,0⟩,⟨2,0⟩,⟨2,1⟩⟩
def attached (u : Attachment) (r : Remedy) := supplemental u ordinary (chosen r) cutoff false loss
def net (u : Attachment) (r : Remedy) (h : Harm) := once u ordinary (chosen r) cutoff false h

theorem ten :
    attached .refusal .suspend = 0 ∧ attached .both .suspend = 10 ∧
    attached .refusal .abandon = 10 ∧ attached .both .abandon = 10 ∧
    net .both .suspend loss = 10 ∧ net .refusal .suspend loss = 10 ∧
    net .refusal .abandon {loss with received:=6} = 4 ∧
    net .both .abandon {loss with received:=10} = 0 ∧
    net .both .suspend {loss with victim:=0} = 0 ∧
    net .both .abandon {loss with generalTests:=false} = 0 ∧
    shield ordinary (chosen .abandon) cutoff false 9 1 0 = true ∧
    shield ordinary (chosen .suspend) cutoff false 9 1 0 = true ∧
    shield ordinary (chosen .suspend) cutoff false 11 1 0 = false ∧
    shield limited (chosen .abandon) cutoff false 9 1 0 = false := by decide

def atTime (t : Moment) (h := loss) (a := ordinary) :=
  once .both a (chosen .abandon) t false h

theorem verifiedLoss :
    atTime ⟨0,0⟩ = 0 ∧ atTime due = 0 ∧
    atTime ⟨2,0⟩ {loss with lossAt:=⟨2,1⟩} = 0 ∧
    atTime ⟨2,0⟩ {loss with received:=6} = 10 ∧
    atTime ⟨2,1⟩ {loss with received:=6} = 4 ∧
    atTime ⟨2,1⟩ {loss with received:=6,settledAt:=due} = 0 ∧
    atTime ⟨2,1⟩ {loss with missed:=due} = 0 ∧
    atTime ⟨2,1⟩ loss {ordinary with xs:=[sent (goods 4) 4 11 due]} = 0 ∧
    atTime ⟨2,1⟩ loss {ordinary with xs:=[sent (goods 4) 4 11 ⟨2,1⟩]} = 10 := by decide

def power : Pair := ⟨price 40,{goods 4 with object:=.service 58},true⟩
theorem special :
    energy .no power cutoff = .yes ∧ energy .yes power cutoff = .no ∧
    energy .unknown power cutoff = .unknown ∧ energy .conflict power cutoff = .conflict ∧
    ceiling ⟨some 5,some 40⟩ 40 = 5 ∧ ceiling ⟨some 5,some 2⟩ 40 = 2 := by decide
end Trials
end Dogma.Exchange

namespace Dogma.Deposit.Trials
open Exchange
def property : Bond := ⟨99,17,1,.agreement,20,10,.doAct,.thing 80,1⟩
def flat : Exchange.Case :=
  ⟨⟨property,realty.debt,true⟩,⟨7,3⟩,[],{}⟩
def unregistered : Deposit.Sale := ⟨80,⟨7,3⟩,false,none⟩

theorem crossover :
    Exchange.available flat 10 .abandon (endDay 8) false =
      defaultRight realty [] unregistered (endDay 8) := by
  apply Exchange.shared realty [] unregistered (endDay 8) flat
  · exact (pair_iff _).mp (by decide)
  · rfl
  · decide
  · rfl
  · exact .nil
  · decide
  · decide
  · exact (received_iff _ _ _ _).mp (by decide)
  · rfl
  · rfl

theorem altered :
    Exchange.available flat 10 .abandon (endDay 8) false = true ∧
    defaultRight realty [title 80] unregistered (endDay 8) = false ∧
    Exchange.available {flat with xs:=[Exchange.sent property 1 9 ⟨7,5⟩]} 10 .abandon
      (endDay 8) false = false ∧
    Exchange.effective flat ⟨.abandon,⟨30,17,⟨7,4⟩,⟨10,20,7⟩⟩⟩ (endDay 8) false = true ∧
    Exchange.effective flat ⟨.abandon,⟨30,17,⟨7,4⟩,⟨10,40,7⟩⟩⟩ (endDay 8) false = false := by decide
end Dogma.Deposit.Trials
