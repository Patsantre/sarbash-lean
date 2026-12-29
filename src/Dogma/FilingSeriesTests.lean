import Dogma.FilingSeriesDecision
set_option autoImplicit false
namespace Dogma.Optional.Filing.Nominal.Presentation.Series
open Alternative Time Demand

namespace Examples
open Nominal.Tests (sent same give choose receipt by20)
def start := choose 40
def former := give 40 20 (some (receipt 40))
def terms := sent same ⟨5,3⟩ former
def silent := {terms with parts:={by20 with provisions:=[]}}
def ask (n := 20) (i := 15) (t := 2) : Tender :=
  ⟨start,{former.offer with uid:=i,time:=⟨5,t⟩,what:={former.offer.what with units:=n}},true,none⟩
def reply (q : Tender) (a := 40) (j := 15) (d := 16) : Tender :=
  {q with acceptance:=some {receipt a with uid:=d,time:=⟨5,3⟩, what:={(receipt a).what with responseTo:=some j}}}
def result (f : File) (q : Tender) (u := Unit.original) (r := Rule.deadline) :=
  read u r f start [former] q

def before (v : Verdict) : Option Line := some ⟨20,v,false,some ⟨20,20,0⟩⟩
def after (v : Verdict) : Option Line := some ⟨20,v,true,some ⟨40,0,0⟩⟩

theorem repeat3618 (r : Rule) :
    result terms (ask 20) .original r=before .yes ∧ result terms (ask 20) .residual r=before .yes ∧
    result terms (reply (ask 20)) .original r=after .yes ∧
    result terms (reply (ask 20)) .residual r=after .yes ∧
    read .original r terms start [] former=some ⟨0,.yes,true,some ⟨20,20,0⟩⟩ := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem difference :
    result silent (ask 20)=before .no ∧ result silent (ask 20) .residual=before .yes ∧
    result silent (reply (ask 20))=after .no ∧ result silent (reply (ask 20)) .residual=after .yes ∧
    result silent (ask 19) .residual=before .no ∧ result silent (ask 21) .residual=none ∧
    result terms (reply (ask 20) 39)=some ⟨20,.yes,false,none⟩ ∧
    result terms (reply (ask 20) 40 12)=some ⟨20,.yes,false,none⟩ := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    result terms (ask 20 12)=none ∧ result terms (ask 20 13)=none ∧
    result terms (ask 20 11)=none ∧ result terms (ask 20 15 1)=none ∧
    result terms (ask 40)=none ∧ result terms (ask 0)=none ∧
    result terms (reply (ask 20) 40 15 13)=none ∧
    result terms {ask 20 with start:={start with uid:=21}}=none ∧
    result terms {ask 20 with offer:={(ask 20).offer with what:={former.offer.what with recipient:=9}}}=none ∧
    read .residual .deadline terms start [former,reply (ask 20)] (ask 1 17 4)=none ∧
    read .residual .deadline terms start [{former with acceptance:=none}] (ask 20)=none := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.Optional.Filing.Nominal.Presentation.Series
