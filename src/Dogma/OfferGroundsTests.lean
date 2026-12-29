import Dogma.OfferGrounds

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
namespace Dogma.OfferScale.MeasuredLot.Cases
open Trial Redress.Cooperate

def item (v : Nat) : Input :=
  {direct with offer:=offer 2 8, sample:=sample v, options:=[⟨{offer 2 8 with received:=true},8⟩]}
def must : Instalments.Policy :=
  {separable:=true,together:=false,inconvenience:=true,
    provisions:=[⟨.terms,71,some 5,some 8⟩]}
def free := {must with provisions:=[]}
def missingHelp (s : DemandTime.Source) (n : Bool) : DefaultTime.Block :=
  ⟨71,13,2,1,⟨5,0⟩,none,.omission s n⟩
def office (s : DemandTime.Source) : Help := ⟨[missingHelp s true],true,true⟩
def wrong := {item 7 with sample:={(item 7).sample with time:=⟨5,5⟩}}

theorem threshold :
    Portion.refusal (tender (item 7) must) = true ∧
    Portion.refusal (tender (item 8) must) = true ∧
    Diary.ask (item 7) = some (.no,10) ∧
    Diary.ask (item 8) = some (.no,10) ∧
    checked (item 7) must = some (.no,10) ∧
    checked (item 8) must = some (.yes,10) ∧
    checked (item 8) free = some (.no,10) ∧
    checked wrong must = some (.unknown,10) ∧
    checked {item 8 with cut:=⟨5,3⟩} must = none ∧
    checked {item 8 with reply:={direct.reply with uid:=33}} must = none := by
  repeat' first | apply And.intro | rfl

theorem remaining :
    checked {item 8 with paid:=[previous 1]} must = some (.yes,9) ∧
    checked {item 8 with paid:=[previous 2]} must = some (.yes,8) ∧
    checked {item 8 with paid:=[previous 3]} must = some (.no,7) ∧
    checked {item 8 with cured:=some ⟨5,6⟩} must = some (.no,10) ∧
    checked {item 8 with reply:={direct.reply with what:={direct.reply.what with refused:=false}}}
      must = some (.no,10) ∧
    checked direct free = Diary.ask direct ∧ checked good must = Diary.ask good := by
  repeat' first | apply And.intro | rfl

theorem alternatives :
    together (item 8) must (office .nature) = (some (.yes,10),true) ∧
    together (item 7) must (office .nature) = (some (.no,10),true) ∧
    either (item 7) must (office .terms) = some .yes ∧
    either (item 7) must (office .law) = some .yes ∧
    either (item 7) must (office .habit) = some .yes ∧
    either (item 7) must (office .act) = some .no ∧
    either (item 7) must {office .terms with noOtherWay:=false} = some .no ∧
    either (item 7) must {office .law with events:=[missingHelp .law false]} = some .no ∧
    either (item 7) must {office .law with events:=[{missingHelp .law true with key:=72}]}
      = some .no ∧
    either (item 7) must {office .law with events:=[block (item 7)]} = some .no ∧
    either wrong must (office .terms) = some .yes ∧
    either wrong must (office .act) = some .unknown := by
  repeat' first | apply And.intro | rfl
end Dogma.OfferScale.MeasuredLot.Cases
