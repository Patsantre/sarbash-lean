import Dogma.CivilPositionMatch
import Dogma.CivilRankedTests
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 6400000
namespace Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal.Tests
open Timing Timing.Civil
open Action.Trials (pay jan30 cal)
open Action.Instalment.Cases (contract deposit time)
open Action.Ranked.Tests (last plus)
def small := pay 900 99 4
def third := pay 1410 100 9
def lower := contract [small,last 101]
def higher := contract [deposit,last 101]
def missed := contract [deposit,last 99,third]
def answer (a : Agreement) := inspect a time jan30 .last .minimum 1
def together (a : Agreement) := common a time jan30 .last .minimum 1
def second (a : Agreement) := date a time jan30 .last .minimum 1
def secondLarge (a : Agreement) := Ranked.date a time jan30 .last .minimum 1

theorem readings :
    second lower=plus ∧ second higher=plus ∧ secondLarge lower=some none ∧
    secondLarge higher=plus ∧ together lower=.differs ∧
    together higher=.one (some ⟨last 101,.clock ⟨2,60⟩ (cal 2016 2 1)⟩) ∧
    answer missed=some (.failed (last 99)) ∧ second missed=some none ∧
    secondLarge missed=some (some ⟨third,.clock ⟨2,90⟩ (cal 2016 2 1)⟩) ∧
    together missed=.differs ∧
    inspect lower time jan30 .last .exact 1=some (.failed (last 101)) ∧
    second (contract [small,last 100])=some (some ⟨last 100,.clock ⟨2,60⟩ (cal 2016 2 1)⟩) := by
  repeat' first | apply And.intro | rfl

theorem proof :
    Ready lower time jan30 ∧ Starts lower time .minimum 1 (last 101) ∧
    ¬ Earlier lower time .minimum (last 101) ∧
    Earlier higher time .minimum (last 101) := by
  have h := (date_iff lower time jan30 .last .minimum 1 (last 101) (.clock ⟨2,60⟩ (cal 2016 2 1))).mp readings.1
  have low := same_iff (a:=lower) (t:=time) (o:=jan30) (v:=.last) (s:=.minimum) (n:=1)
    (e:=last 101) (r:=.clock ⟨2,60⟩ (cal 2016 2 1)) readings.1
  have high := same_iff (a:=higher) (t:=time) (o:=jan30) (v:=.last) (s:=.minimum) (n:=1)
    (e:=last 101) (r:=.clock ⟨2,60⟩ (cal 2016 2 1)) readings.2.1
  exact ⟨h.1,h.2.1,fun m => (show secondLarge lower≠plus by decide) (low.mpr m),
    high.mp readings.2.2.2.1⟩

theorem identity :
    answer (contract [{small with what:={small.what with giver:=11}},last 101])=some .waiting ∧
    answer (contract [{small with what:={small.what with recipient:=11}},last 101])=some .waiting ∧
    answer (contract [{small with deal:=91},last 101])=some .waiting ∧
    answer (contract [{small with what:={small.what with forKey:=44}},last 101])=some .waiting ∧
    answer (contract [small,{last 101 with uid:=small.uid}])=none ∧
    answer (contract [small,{last 101 with time:=small.time}])=none ∧
    answer (contract [last 101,small])=none ∧
    answer (contract [deposit,last 201])=none ∧
    inspect lower ⟨1,1379⟩ jan30 .last .minimum 1=some .waiting ∧
    inspect lower ⟨1,1380⟩ jan30 .last .minimum 1=answer lower ∧
    answer {lower with complete:=false}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.ExchangeTime.Linked.CivilTerm.Action.Ordinal.Tests
