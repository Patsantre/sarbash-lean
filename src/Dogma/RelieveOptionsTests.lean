import Dogma.RelieveOptionsMotive
import Dogma.CeilingChoiceTests
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace Dogma.Redress.Cap.Relieve.Tests
open Intent.Tests (known simple untimed)
open Intent (views)

def priorDate : Moment := ⟨4,1⟩
def occurrence : Moment := ⟨4,2⟩
def laterDate : Moment := ⟨4,3⟩
def clause (t : Moment) (n : Nat) : Clause :=
  {known.terms with signed := t,cap := n}
def old (x : Intent.File) (c : Clause) (r := Reach.author) :=
  views {x with terms := c} r .part .leaveOpen
def joined (t : Moment) : Clause := {clause t 60 with adhesion := true,intent := false}


theorem D2327_order :
    old simple (joined priorDate) = [⟨.absence,false,true,false,80⟩] ∧
    old simple (joined priorDate) .common = [⟨.absence,false,false,false,60⟩] ∧
    old simple {joined priorDate with consumer := true} .common =
      [⟨.absence,false,true,false,80⟩] ∧
    old simple (joined occurrence) = [] ∧
    Trials.amount .author (joined occurrence) = 60 ∧
    old simple (joined laterDate) = [⟨.absence,false,false,false,60⟩] ∧
    old simple {joined laterDate with otherBar := true} = [⟨.absence,false,false,false,80⟩] ∧
    old simple {joined laterDate with byParty := 2} = [] ∧
    old simple (joined ⟨6,1⟩) = [] ∧
    old simple {joined laterDate with consumer := true,adhesion := false} =
      [⟨.absence,false,false,false,60⟩] := by
  repeat' first | apply And.intro | rfl

theorem D2372_prior :
    Fault.Intent.Agreement.future Cases.part (clause priorDate 60) priorDate = true ∧
    Fault.Intent.Agreement.future Cases.part (clause priorDate 0) priorDate = true ∧
    Fault.Intent.Agreement.future Cases.part (joined priorDate) priorDate = false ∧
    old known (clause priorDate 60) = [⟨.intent,true,false,true,80⟩] ∧
    old known (clause priorDate 0) = [⟨.intent,true,false,true,80⟩] ∧
    old {known with statute := none} (clause priorDate 0) = [⟨.intent,true,false,true,100⟩] ∧
    old simple (clause priorDate 60) = [⟨.absence,false,false,true,60⟩] ∧
    old known {clause priorDate 60 with byParty := 9} = [] ∧
    old {known with facts := {known.facts with grade := some (priorDate,.deliberate)}}
      (clause priorDate 60) = [] := by
  repeat' first | apply And.intro | rfl

def release := clause laterDate 0
def lateLoss : Intent.File :=
  {known with loss := {known.loss with atTime := ⟨5,1⟩},docket := {known.docket with date := ⟨5,1⟩}}

theorem D2373_after :
    old known (clause laterDate 60) = [⟨.intent,true,false,false,60⟩] ∧
    old known release = [⟨.intent,true,false,false,0⟩] ∧
    old known (clause occurrence 0) = [] ∧
    old known {release with intent := false} = [⟨.intent,true,false,false,80⟩] ∧
    old known {release with otherBar := true} = [⟨.intent,true,false,false,80⟩] ∧
    old known {release with byParty := 2} = [] ∧
    old {known with loss := {known.loss with victim := 2}} release = [] ∧
    old {known with finding := ⟨⟨5,1⟩,.no⟩} release = [] ∧
    old {known with cut := laterDate} release = [] ∧
    old untimed release = [⟨.burden,false,false,false,0⟩,⟨.burden,true,false,false,0⟩] ∧
    old {untimed with cut := ⟨5,1⟩} release = [] ∧
    old lateLoss release = [⟨.intent,true,false,false,0⟩] ∧
    old {lateLoss with docket := known.docket} release = [] ∧
    old {lateLoss with cut := ⟨5,0⟩} release = [] := by
  repeat' first | apply And.intro | rfl



def fee : Forfeit.Title :=
  ⟨Cases.part,.missing,⟨2,0⟩,none,.money 1,⟨.contract,⟨60,0,none⟩⟩⟩
def suit : Nature.Suit :=
  ⟨Cases.part,occurrence,Cases.part.answer,none,none,[],false,true,false⟩
def policy : Nature.Policy := ⟨.openRule,.lastResort⟩
def both : Case :=
  ⟨{known with terms := release},fee,false,suit,3,.yes,true,.missing,none,true,some 0,false⟩
def ask (h : Case) := evaluate h .author .part policy
def earlier := redated both priorDate
def limitBoth : Case :=
  {both with file := {known with terms := clause laterDate 30},penalty := some 20}
def applyClause (c : Clause) := {both with file := {known with terms := c}}

theorem timeline :
    original both = 80 ∧ charge both = 60 ∧
    ask earlier = some ⟨80,60,true,false,true⟩ ∧
    ask (redated both occurrence) = none ∧
    ask both = some ⟨0,0,true,false,false⟩ ∧
    ask (applyClause (clause priorDate 60)) = some ⟨80,60,true,false,true⟩ ∧
    ask (applyClause (clause laterDate 60)) = some ⟨60,0,true,false,false⟩ ∧
    ask (redated limitBoth priorDate) = some ⟨80,60,true,false,true⟩ ∧
    ask limitBoth = some ⟨30,20,true,false,false⟩ ∧
    ask {limitBoth with penalty := none} = some ⟨30,60,true,false,false⟩ ∧
    ask {limitBoth with losses := false} = some ⟨80,20,true,false,false⟩ ∧
    ask (applyClause {clause priorDate 0 with adhesion := true}) =
      some ⟨80,60,true,true,true⟩ ∧
    evaluate (applyClause {clause priorDate 0 with adhesion := true}) .common .whole policy =
      some ⟨80,60,true,false,true⟩ := by
  repeat' first | apply And.intro | rfl

theorem oneFact :
    ask both = some ⟨0,0,true,false,false⟩ ∧
    ask {both with losses := false,penalty := none} = some ⟨80,60,true,false,false⟩ ∧
    ask {both with vote := .no} = some ⟨80,60,true,false,false⟩ ∧
    ask {both with vote := .unknown} = none ∧ ask {both with vote := .conflict} = none ∧
    ask {both with actor := 2} = none ∧ ask {both with actor := 9} = none ∧
    ask {both with debtorAgrees := false} = some ⟨80,60,true,false,false⟩ ∧
    ask {both with losses := false} = some ⟨80,0,true,false,false⟩ ∧
    ask {both with penalty := none} = some ⟨0,60,true,false,false⟩ ∧
    ask {both with fineBar := true} = some ⟨0,60,true,false,false⟩ ∧
    ask (applyClause {release with intent := false}) = some ⟨80,60,true,false,false⟩ ∧
    ask (applyClause {release with otherBar := true}) = some ⟨80,60,true,false,false⟩ ∧
    ask {both with trigger := .quality} = some ⟨80,60,true,false,false⟩ ∧
    ask {both with episode := some occurrence} = some ⟨0,0,true,false,false⟩ ∧
    ask {both with episode := some ⟨4,4⟩} = some ⟨80,60,true,false,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    ask (applyClause {release with deal := 99}) = none ∧
    ask (applyClause {release with debt := 22}) = none ∧
    ask (applyClause {release with beneficiary := 3}) = none ∧
    ask (applyClause {release with byParty := 2}) = none ∧
    ask {both with file := {untimed with terms := release}} = none ∧
    ask {both with file := {simple with terms := release}} = none ∧
    ask {both with title := {fee with chosen := ⟨.contract,⟨0,0,none⟩⟩}} = none ∧
    ask {both with title := {fee with cause := .quality}} = none ∧
    ask {both with title := {fee with effective := laterDate}} = none ∧
    ask {both with title := {fee with expires := some occurrence}} = none ∧
    ask {both with title := {fee with countervalue := .money 2}} = none ∧
    ask {both with title := {fee with chosen := ⟨.contract,⟨60,1,none⟩⟩}} = none ∧
    ask {both with title := {fee with obligation := {Cases.part with key := 8}}} = none ∧
    ask {both with suit := {suit with obligation := {Cases.part with key := 8}}} = none ∧
    ask {both with suit := {suit with completed := some priorDate}} = none ∧
    ask (redated both ⟨6,1⟩) = none ∧
    ask {applyClause (clause laterDate 80) with penalty := some 60} =
      some ⟨80,60,true,false,false⟩ ∧
    ask {applyClause (clause laterDate 81) with penalty := some 61} =
      some ⟨80,60,true,false,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem natureControls :
    ask both = some ⟨0,0,true,false,false⟩ ∧
    ask {both with suit := {suit with possible := false}} = some ⟨0,0,false,false,false⟩ ∧
    ask {both with suit := {suit with limits := [.law]}} = some ⟨0,0,false,false,false⟩ ∧
    ask {both with suit := {suit with completed := some ⟨5,1⟩}} = some ⟨0,0,false,false,false⟩ ∧
    ask {both with suit := {suit with closed := some ⟨5,1⟩}} = some ⟨0,0,false,false,false⟩ ∧
    ask {both with suit := {suit with completed := some ⟨6,1⟩}} = some ⟨0,0,true,false,false⟩ := by
  repeat' first | apply And.intro | rfl



theorem witnesses :
    Valid earlier ∧ Valid both ∧ Waiver both ∧ 0 < original both ∧
    ∃ e : Item Delivery, e.time = both.file.cut ∧ Qualifies (principal both) e ∧
      (balance (principal both) both.file.cut [e]).openAmount = 0 := by
  have e : ask earlier = some ⟨80,60,true,false,true⟩ := rfl
  have l : ask both = some ⟨0,0,true,false,false⟩ := rfl
  have pos : 0 < original both := by decide
  exact ⟨((computed ..).mp e).1,((computed ..).mp l).1,(waiver_iff l pos).mp ⟨rfl,rfl⟩,
    pos,directPerformance l rfl⟩

theorem moved :
    ask (redated earlier laterDate) = some ⟨0,0,true,false,false⟩ ∧
    ¬Prior400 earlier .author ∧
    Reaches 80 60 80 ∧ ¬Reaches 0 0 80 := by
  have a : ask earlier = some ⟨80,60,true,false,true⟩ := rfl
  have b : Both earlier 0 := ⟨⟨rfl,rfl,rfl,by simp [earlier,redated,both]⟩,rfl,rfl,rfl,rfl,rfl⟩
  have m := movePast a rfl b (t := laterDate) rfl rfl
  have z := lostProtection a rfl b rfl rfl
  exact ⟨m.2.2.2,z.2.1,(z.2.2 80).mpr (by decide)⟩




def delayed : Case := {both with file := {lateLoss with terms := release}}

theorem timeOfLoss :
    occurredByChoice earlier = false ∧ occurredByChoice both = true ∧
    occurredByChoice delayed = false ∧ ask delayed = some ⟨0,0,true,false,false⟩ ∧
    ask {delayed with file := {delayed.file with docket := known.docket}} = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem lossMayFollowSigning :
    ¬∀ h o, ask h = some o → Waiver h → occurredByChoice h = true := by
  intro all
  have a : ask delayed = some ⟨0,0,true,false,false⟩ := rfl
  have f := all delayed _ a ((waiver_iff a (by decide)).mp ⟨rfl,rfl⟩)
  exact Bool.noConfusion f



def zeroLaw : Case :=
  {both with file := {both.file with statute := some (Trials.law 0)},losses := false}

theorem notEveryZeroIsWaiver :
    ¬∀ h o, ask h = some o → o.damages = 0 → o.fine = 0 → Waiver h := by
  intro all
  have a : ask zeroLaw = some ⟨0,0,true,false,false⟩ := rfl
  exact Bool.noConfusion (all zeroLaw _ a rfl rfl).2.2.1



theorem fineAlone :
    ask {both with losses := false} = some ⟨80,0,true,false,false⟩ ∧
    (∀ g, Reaches 80 60 g ↔ Reaches 80 0 g) := by
  refine ⟨rfl,?_⟩
  unfold Reaches
  omega

theorem options :
    (∀ x y, Available earlier .author .part policy x y ↔ x = 80 ∧ y = 60) ∧
    (∀ x y, Available both .author .part policy x y ↔ x ≤ 80 ∧ y ≤ 60) := by
  obtain ⟨e,b,w,_⟩ := witnesses
  constructor
  · intro x y
    have ag : Agreement earlier := w.1
    rw [options_iff _ _ _ _ _ _ e ag rfl rfl rfl]
    change (true = true ∧ x = 80 ∧ y = 60 ∨ false = true ∧ _) ↔ _
    simp
  · intro x y
    rw [options_iff _ _ _ _ _ _ b w.1 rfl rfl rfl]
    change (false = true ∧ _ ∨ true = true ∧ x ≤ 80 ∧ y ≤ 60) ↔ _
    simp

end Dogma.Redress.Cap.Relieve.Tests
