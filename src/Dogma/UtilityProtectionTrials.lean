import Dogma.UtilityProtection

set_option autoImplicit false
namespace Dogma.Exchange.Restriction.Supply.Trials
open Dogma.Exchange.Trials (power due cutoff)

def station : Order := ⟨power,due,[],true,⟨7,8,7,58,69⟩,⟨69,1,.water,[0,1,2,3]⟩,cutoff⟩
def decree (a : Act) : Rule := ⟨.water,cutoff,⟨2,2⟩,a⟩
def safeguard := decree ⟨true,false⟩
def acts := [safeguard,decree ⟨false,true⟩]

theorem old (a : Act) : options station [decree a] = [Restriction.answer a] := by
  cases a with
  | mk s r => cases s <;> cases r <;> rfl

theorem stationLaw : outsiders station = [2,3] ∧
    options station acts = [(false,true),(true,false)] ∧
    options station [] = [] ∧
    options station [decree ⟨true,true⟩] = [(false,false)] ∧
    options station [decree ⟨false,false⟩] = [(true,true)] ∧
    options {station with site:={station.site with consumers:=[]}} acts =
      options station acts := by
  repeat' first | apply And.intro | rfl

theorem binding :
    options {station with site:={station.site with owner:=2}} acts = [] ∧
    options {station with meter:={station.meter with supply:=59}} acts = [] ∧
    options {station with meter:={station.meter with agreement:=8}} acts = [] ∧
    options {station with site:={station.site with use:=.shop}} acts = [] ∧
    options {station with pair:={power with interlocked:=false}} acts = [] ∧
    options {station with complete:=false} acts = [] := by
  repeat' first | apply And.intro | rfl

theorem horizon :
    options {station with today:=due} acts = [] ∧
    options {station with today:=⟨2,0⟩} [safeguard] = [(true,true)] ∧
    options station [safeguard] = [(false,true)] ∧
    options {station with today:=⟨2,2⟩} [safeguard] = [(true,true)] ∧
    options station [{safeguard with sector:=.heating}] = [(true,true)] ∧
    options {station with entries:=[Exchange.sent (price 40) 40 2 due]} acts = [] ∧
    options {station with entries:=[Exchange.sent (price 40) 1 2 due]} acts = [] ∧
    options {station with entries:=[Exchange.sent (price 40) 40 2 ⟨2,2⟩]} acts =
      options station acts := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Restriction.Supply.Trials
