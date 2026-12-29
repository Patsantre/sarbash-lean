import Dogma.CreditPrice
set_option autoImplicit false
namespace Dogma.Interest.Deferred.Tests

def item := {Sale.terms with concluded:=⟨0,1⟩,price:=100}
def draft : Project := ⟨1,item,4,.silent,.refinancing⟩
def pay (i n d : Nat) := {Sale.pay with uid:=i,time:=⟨d,3⟩,what:={Sale.pay.what with units:=n}}
def early : RateSpan := ⟨.refinancing,1,5,1⟩
def late : RateSpan := ⟨.refinancing,5,8,2⟩
def full : Story := ⟨draft,[draft],Origin.both,.commercialCompany,.commercialCompany,.silent,
  {Sale.give with time:=⟨1,1⟩},[pay 3 100 8],⟨8,3⟩,[late,early]⟩
def part := {full with payments:=[pay 3 40 5,pay 4 60 8]}
def edit (s : Story) (d : Project) := {s with project:=d,archive:=[d]}
def readAt (s : Story) := estimate s .citation .received
def entrepreneur := {part with buyer:=.individualBusiness}
def household := {part with seller:=.household,buyer:=.household}
def signed := {draft with onCredit:=.includeFee,percentage:=.agreed 3}

theorem title :
    readAt full=some (8,1000) ∧ readAt part=some (8,760) ∧
    readAt entrepreneur=none ∧ estimate entrepreneur .businessAssumption .received=some (8,760) ∧
    estimate part .agreementPreferred .received=none ∧
    readAt (edit part {draft with onCredit:=.excludeFee})=none ∧
    readAt {part with statute:=.excludeFee}=none ∧
    readAt {part with statute:=.unknown}=none ∧
    readAt household=none ∧
    estimate (edit household signed) .agreementPreferred .received=some (8,1740) ∧
    readAt (edit {part with statute:=.excludeFee} signed)=none ∧
    readAt {part with project:=signed}=none ∧
    readAt {part with approvals:={Origin.both with votes:=[⟨10,1⟩,⟨20,2⟩]}}=none := by
  repeat' first | apply And.intro | rfl

theorem periods :
    estimate part .citation .overdue=some (8,360) ∧
    estimate {full with payments:=[pay 3 100 4]} .citation .overdue=some (4,0) ∧
    readAt {full with payments:=[pay 3 100 4]}=some (4,300) ∧
    lastDay {part with table:=[early]}=some 8 ∧
    readAt {part with table:=[early]}=none ∧
    readAt {part with table:=[early,late,late]}=none ∧
    readAt {part with table:=[early,{late with kind:=.lending}]}=none ∧
    readAt {part with table:=[early,{late with since:=6}]}=none ∧
    readAt {part with table:=[early,late,{late with kind:=.other}]}=some (8,760) ∧
    readAt (edit {part with table:=[]} signed)=some (8,1740) ∧
    readAt (edit part {draft with percentage:=.unclear})=none := by
  repeat' first | apply And.intro | rfl

theorem limit :
    readAt (edit part {draft with dueDay:=1})=none ∧
    readAt {full with cut:=⟨8,2⟩}=none ∧
    readAt {part with payments:=[pay 3 40 5]}=none ∧
    readAt {part with payments:=[pay 3 40 0,pay 4 60 8]}=none ∧
    readAt {part with payments:=[pay 3 40 5,pay 3 60 8]}=none ∧
    readAt {part with payments:=[pay 4 60 8,pay 3 40 5]}=none ∧
    readAt {part with payments:=[pay 3 40 5,{pay 4 60 8 with deal:=8}]}=none ∧
    readAt {full with payments:=[{pay 3 100 8 with what:=⟨8,10,20,.money 1,100⟩}]}=none ∧
    readAt {full with delivery:={full.delivery with what:={Sale.give.what with object:=.thing 7}}}=none ∧
    readAt {full with payments:=[pay 3 100 1]}=some (1,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Interest.Deferred.Tests
