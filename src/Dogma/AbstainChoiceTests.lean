import Dogma.AbstainChoiceEffect
set_option autoImplicit false

namespace Dogma.Alternative.Abstain.Trials



def A := refrain
def B := Returned.Negative.other
def defT : Parts.Rules := {Parts.Trials.last with a := Returned.Negative.terms}
def defK := {defT with a := {defT.a with grantTo := some ⟨.contract,.creditor⟩}}
def defD := {defT with a := {defT.a with grantTo := none}}
def express := {defT with view := {after := .expression}}
def due : Moment := ⟨8,3⟩
def next : Moment := ⟨8,4⟩
def beginAt : Moment := ⟨8,5⟩
def middle : Moment := ⟨9,1⟩
def after : Moment := ⟨9,2⟩
def last : Moment := ⟨10,0⟩
def far : Moment := ⟨10000,0⟩

def tellA := Returned.Negative.tell defT.a A next 11
def tellB := Returned.Negative.tell defT.a B next 12
def imitation := Returned.supply defT.a A beginAt 14
def byK (u : Moment) := oral 21 20 10 A u.day u.pos
def byT (u : Moment) : Event := ⟨22,17,u,⟨17,30,A,.oral 10 true⟩⟩
def openShop (kind : Nat) (u : Moment) (key := 40) (actor := 10) : Item Deed :=
  ⟨key,0,u,⟨actor,.shop 1 kind⟩⟩

def diary := sample defT.a beginAt last far
def quiet := diary []
def oneB := diary [openShop 6 middle]
def oneA := diary [openShop 5 middle]
def both := diary [openShop 6 middle,openShop 5 after 41]
def reqA := (owes defT.a A).answer
def reqB := (owes defT.a B).answer
def allEvents : Span := ⟨.register 17 17,⟨1,0⟩,far⟩
def aSpan := Span.mk (.conduct 10 A.object)
def bSpan := Span.mk (.conduct 10 B.object)
def unobserved := {quiet with spans := [allEvents]}
def noFile := {quiet with spans := []}
def gap := {oneB with spans := [allEvents,bSpan beginAt last,
  aSpan after last, aSpan beginAt ⟨9,0⟩]}
def full := {oneB with spans := [allEvents,bSpan beginAt last,
  aSpan after last, aSpan beginAt middle]}
def fields := {oneB with spans := [allEvents,aSpan beginAt last,bSpan beginAt middle]}
def wrongObserver := {oneB with spans := [allEvents,bSpan beginAt last,
  ⟨.conduct 11 A.object,beginAt,last⟩]}


theorem oldAndNew :
    Parts.decideAt defT far [tellA,imitation] = .decided (.selectOne 10) ∧
    Parts.decideAt express far [tellA,imitation] = .decided (.claim (owes defT.a A)) ∧
    decideAt defT far [tellA,imitation] = some (.decided (.selectOne 10)) ∧
    inspect quiet far defT .completion [tellA,imitation] = some (.power 10) ∧
    inspect oneB far defT .completion [tellA,imitation] = some (.fixed (.silent last A)) ∧
    decideAt defT far [tellA,imitation] (some (oneB,.completion)) =
      some (.decided .discharged) ∧
    inspect quiet far express .completion [tellA,imitation] = some (.fixed (.regular tellA)) ∧
    decideAt express far [tellA,imitation] (some (quiet,.completion)) =
      some (.decided .discharged) := by
  repeat' first | apply And.intro | rfl

theorem prescription :
    required defT.a [] = false ∧ required defT.a [A] = true ∧
    required defT.a [B] = true ∧ required defT.a [A,B] = false ∧
    required defT.a [work] = false ∧ required defT.a [A,A] = false ∧
    goal quiet due defT .first [] = some (.outstanding [A,B]) ∧
    may quiet due defT .first [] 30 A = true ∧ may quiet due defT .first [] 10 A = false ∧
    goal quiet next defT .first [] = some (.outstanding [A,B]) ∧
    may quiet next defT .first [] 10 A = true ∧ may quiet next defT .first [] 10 B = true ∧
    demand quiet next defT .first [] [reqA] = false ∧
    may quiet next express .first [tellA] 10 B = false ∧
    goal quiet next express .first [tellA] = some (.fulfilled A) ∧
    ask quiet next express .first [tellA] = some (.claim (owes defT.a A)) ∧
    goal quiet far defT .first [] = some (.outstanding [A,B]) ∧
    ask quiet far defT .first [] = some (.selectOne 10) := by
  repeat' first | apply And.intro | rfl


theorem coverage :
    covers gap.spans (.conduct 10 A.object) beginAt last = false ∧
    covers full.spans (.conduct 10 A.object) beginAt last = true ∧
    inspect noFile next defK .completion [] = none ∧
    inspect unobserved next defK .completion [] = some (.power 10) ∧
    inspect unobserved last defK .completion [] = none ∧
    inspect unobserved last defK .first [] = none ∧
    inspect wrongObserver last defK .completion [] = none ∧
    inspect gap last defK .completion [] = none ∧
    inspect full last defK .completion [] = some (.fixed (.silent last A)) ∧
    result fields last defK .first [] = some (.silent middle A,.restraint .completed) ∧
    result fields last defK .completion [] = none ∧
    result unobserved far express .completion [tellA] =
      some (.regular tellA,.restraint .incompleteData) ∧
    ask unobserved far express .completion [tellA] = none := by
  repeat' first | apply And.intro | rfl

theorem missingMiddle :
    ¬ Covered gap.spans (.conduct 10 A.object) beginAt last ∧
    ¬ Recorded gap.spans (.conduct 10 A.object) middle ∧
    Covered full.spans (.conduct 10 A.object) beginAt last := by
  rw [← covers_iff,← recorded_iff,← covers_iff]
  decide


theorem twoMoments :
    progress defT.a oneB next A = .upcoming ∧
    progress defT.a oneB beginAt A = .stillRunning ∧
    inspect oneB beginAt defT .first [] = some (.power 10) ∧
    result oneB middle defT .first [] = some (.silent middle A,.restraint .stillRunning) ∧
    inspect oneB middle defT .completion [] = some (.power 10) ∧
    result oneB last defT .first [] = some (.silent middle A,.restraint .completed) ∧
    result oneB last defT .completion [] = some (.silent last A,.restraint .completed) ∧
    result oneA last defT .completion [] = some (.silent last B,.restraint .completed) ∧
    result oneB last defK .completion [] = some (.silent last A,.restraint .completed) ∧
    result oneA last defK .completion [] = some (.silent last B,.restraint .completed) ∧
    result oneA last {defK with a := {defK.a with acts := [B,A]}} .completion [] =
      some (.silent last B,.restraint .completed) := by
  repeat' first | apply And.intro | rfl


theorem noGuess :
    several defT.a quiet last = true ∧ survivors defT.a quiet last = [A,B] ∧
    progress defT.a quiet last A = .completed ∧ progress defT.a quiet last B = .completed ∧
    inspect quiet far defT .completion [] = some (.power 10) ∧
    inspect (diary [openShop 6 middle 40 11]) last defT .completion [] = some (.power 10) ∧
    inspect (diary [openShop 7 middle]) last defT .completion [] = some (.power 10) ∧
    inspect (diary [openShop 6 next]) last defT .completion [] = some (.power 10) ∧
    inspect (diary [openShop 6 ⟨10,1⟩]) far defT .completion [] = some (.power 10) ∧
    inspect (diary [openShop 6 beginAt]) beginAt defT .first [] =
      some (.fixed (.silent beginAt A)) ∧
    inspect (diary [openShop 6 last]) last defT .completion [] =
      some (.fixed (.silent last A)) ∧
    survivors defT.a both last = [] ∧ several defT.a both last = false ∧
    inspect both last defT .completion [] = some (.power 10) ∧
    result both last defT .first [] = some (.silent middle A,.restraint .violation) ∧
    ask both last defT .first [] = none := by
  repeat' first | apply And.intro | rfl

theorem earlierWins :
    inspect oneA far defK .completion [byK due] = some (.fixed (.regular (byK due))) ∧
    result oneA far defK .completion [byK due] = some (.regular (byK due),.restraint .violation) ∧
    inspect oneA far defK .completion [byK next] = some (.fixed (.silent last B)) ∧
    inspect oneA far defT .completion [byT due] = some (.fixed (.regular (byT due))) ∧
    inspect oneA far defT .completion [byT next] = some (.fixed (.silent last B)) ∧
    inspect oneA far defT .completion [oral 11 30 10 A 8 3] = some (.fixed (.silent last B)) ∧
    inspect oneA far defD .completion [byK due] = some (.power 20) ∧
    inspect oneA far defD .completion [byK next] = some (.fixed (.regular (byK next))) ∧
    result oneA far express .first [tellA,tellB] = none ∧
    result oneA far express .first [tellA,{tellB with time := after}] =
      some (.regular tellA,.restraint .violation) ∧
    inspect oneB far express .first [oral 11 10 20 B 9 1] = some .tie ∧
    result oneB far express .first [oral 11 10 20 B 9 2] =
      some (.silent middle A,.restraint .completed) ∧
    result quiet far express .completion [oral 11 10 20 A 9 1] =
      some (.regular (oral 11 10 20 A 9 1),.lateWords .completed) ∧
    ask quiet far express .completion [oral 11 10 20 A 9 1] = none := by
  repeat' first | apply And.intro | rfl

def msg (v : Option Moment) := letter 70 10 20 A ⟨7,0⟩ v
def dBefore := {defD with view := {count := .sent}}
def aDraft := {A with units := 2}

theorem declarations :
    inspect quiet due defD .first [oral 11 10 20 A 8 3] =
      some (.fixed (.regular (oral 11 10 20 A 8 3))) ∧
    inspect quiet due defD .first [oral 11 10 30 A 8 3] = some (.power 10) ∧
    inspect quiet due defD .first [oral 11 10 20 aDraft 8 3] = some (.power 10) ∧
    inspect quiet next defD .first [msg (some next)] = some (.power 20) ∧
    inspect quiet next dBefore .first [msg (some next)] =
      some (.fixed (.regular {msg (some next) with time := ⟨7,0⟩})) ∧
    result quiet far defD .first [msg (some due)] =
      some (.regular (msg (some due)),.restraint .completed) ∧
    result quiet far defD .first [msg none] = none ∧
    inspect quiet next defD .first [msg (some ⟨6,0⟩)] = none ∧
    decideAt defD next [msg (some ⟨6,0⟩)] (some (quiet,.first)) = some .impossibleDates ∧
    decideAt express last [tellA,tellA] (some (quiet,.first)) = some .duplicate ∧
    decideAt express last [tellA,tellB] (some (quiet,.first)) = some .orderOpen := by
  repeat' first | apply And.intro | rfl

theorem directions :
    demand oneB middle defT .first [] [reqA] = true ∧
    demand oneB middle defT .first [] [reqB] = false ∧
    demand oneB middle defT .first [] [reqA,reqB] = false ∧
    demand oneB middle defT .first [] [{reqA with conduct := .doAct}] = false ∧
    demand oneB middle defT .first [] [{reqA with byWhom := 10,against := 20}] = false ∧
    demand oneB middle defT .completion [] [reqA] = false ∧
    demand oneB last defT .first [] [reqA] = false ∧
    demand quiet next defD .first [byK next] [reqA] = true ∧
    DemandTime.insist .still (owes defT.a A) .presentation
      {clause := ⟨.contract,.date,some ⟨8,10⟩⟩} far due [] = false ∧
    DemandTime.insist .still (owes orderWork work) .presentation
      DemandTime.blank next due [] = true ∧
    DemandTime.insist .still (owes orderWork work) .presentation
      {DemandTime.blank with excludeInitiative := some .nature} next due [] = false := by
  repeat' first | apply And.intro | rfl


def long (action : Moment) :=
  sample defD.a ⟨7,0⟩ last far [openShop 6 action]
def during (e : Moment) :=
  sample defD.a ⟨7,0⟩ e far [openShop 6 ⟨8,2⟩]

theorem shifting :
    inspect (long due) last defD .first [] = some (.fixed (.silent due A)) ∧
    inspect (long next) last defD .first [] = some (.power 20) ∧
    inspect (long due) last defD .completion [] = some (.power 20) ∧
    inspect (during due) last defD .completion [] = some (.fixed (.silent due A)) ∧
    inspect (during next) last defD .completion [] = some (.power 20) ∧
    inspect (long next) last defK .first [] = some (.power 10) ∧
    inspect (long next) last defK .completion [] = some (.power 10) ∧
    inspect (long next) last defT .completion [] = some (.power 10) ∧
    inspect oneA last defT .completion [] = some (.fixed (.silent last B)) := by
  repeat' first | apply And.intro | rfl


theorem invalid :
    inspect (diary [openShop 6 middle,openShop 5 after]) last defK .first [] = none ∧
    inspect (diary [openShop 6 after,openShop 5 middle 41]) last defK .first [] = none ∧
    inspect (diary [openShop 6 middle,openShop 5 middle 41]) last defK .first [] = none ∧
    inspect (diary [openShop 6 middle 11]) last express .first [tellA] = none ∧
    inspect {quiet with start := last} last defT .first [] = none ∧
    inspect {quiet with spans := aSpan last next :: quiet.spans} last defT .first [] = none ∧
    inspect {quiet with spans := [⟨.register 17 171,⟨1,0⟩,far⟩]} next defT .first [] = none ∧
    inspect quiet last {defT with a := {defT.a with acts := [A,A]}} .first [] = none ∧
    inspect quiet last {defT with a := {defT.a with acts := [A,aDraft]}} .first [] = none := by
  repeat' first | apply And.intro | rfl

def combined := {defD with a := {defD.a with acts := [A,B,sum]}}
def multi := {defD with a := {defD.a with acts := [A,B,⟨.abstain,.shop 1 7,1⟩]}}
def three (ds : List (Item Deed)) := sample multi.a ⟨7,0⟩ due far ds
def twoGone := three [openShop 7 ⟨7,1⟩,openShop 6 ⟨8,1⟩ 41]


theorem harder :
    inspect (three [openShop 6 ⟨7,1⟩]) due multi .first [] = some (.power 10) ∧
    inspect twoGone ⟨7,1⟩ multi .first [] = some (.power 10) ∧
    result twoGone ⟨8,1⟩ multi .first [] =
      some (.silent ⟨8,1⟩ A,.restraint .stillRunning) ∧
    result twoGone due multi .completion [] = some (.silent due A,.restraint .completed) ∧
    inspect twoGone due combined .first [] = some (.power 10) ∧
    inspect twoGone due combined .completion [] = some (.power 10) ∧
    result quiet far combined .completion [oral 32 10 20 A 8 1] =
      some (.regular (oral 32 10 20 A 8 1),.restraint .completed) := by
  repeat' first | apply And.intro | rfl

open Parts.Trials in
theorem previous :
    decideAt Parts.Trials.last cut [say,forty,sixty] (some (quiet,.first)) = some done ∧
    decideAt Parts.Trials.last cut [forty,sixty] (some (quiet,.completion)) = some done ∧
    decideAt Parts.Trials.last cut [forty,pay 3 60 4] (some (quiet,.first)) = some (free 20) ∧
    decideAt first cut [forty,pay 3 60 4] (some (quiet,.first)) = some done ∧
    decideAt fromK cut [late40,late60] (some (quiet,.completion)) = some done ∧
    decideAt fromT cut [late40,late60] (some (quiet,.completion)) = some done ∧
    ask quiet ⟨8,2⟩ first .first [forty,sixty] = some (.claim {owes orderWork sum with units := 60}) ∧
    ask quiet cut combined .first [forty,sixty] = some .discharged ∧
    ask quiet cut combined .first [say,forty,sixty] = some .discharged ∧
    ask quiet cut combined .first [oral 31 10 20 A 8 1,forty,sixty] =
      some (.claim (owes combined.a A)) ∧
    ask quiet far combined .first [] = some (.selectOne 20) ∧
    goal quiet far combined .first [] = some (.outstanding [A,B,sum]) := by
  repeat' first | apply And.intro | rfl



theorem profileCases :
    profile gap last defT [] = none ∧ profile quiet middle defT [] = none ∧
    profile unobserved last defT [] = none ∧ profile quiet last defT [] = some .severalKept ∧
    profile oneB last defT [] = some (.oneKept A) ∧
    profile oneA last defT [] = some (.oneKept B) ∧
    profile both last defT [] = some .noneKept ∧
    profile quiet last express [tellA] = some .severalKept ∧
    ask quiet last defT .completion [tellA] = some (.selectOne 10) ∧
    ask quiet last express .completion [tellA] = some .discharged ∧
    profile oneB last express [tellB] = some (.oneKept A) ∧
    ask oneB last express .completion [tellB] = none ∧
    ask oneB last defT .completion [tellB] = some .discharged ∧
    profile fields last defT [] = none ∧
    ask fields last defT .first [] = some .discharged := by
  repeat' first | apply And.intro | rfl


def same55 : Parts.Rules :=
  {Parts.Trials.last with a := ⟨51,702,11,23,⟨1,0⟩,⟨5,9⟩,
    [⟨.doAct,.money 2,100⟩,⟨.doAct,.thing 9,1⟩,⟨.abstain,.shop 4 9,1⟩],none,.agreement⟩}
def empty55 (t : Moment) := sample same55.a beginAt last t []

theorem oneThing :
    Parts.decideAt same55 far [] = .decided (.selectOne 23) ∧
    decideAt same55 far [] (some (empty55 far,.completion)) = some (.decided (.selectOne 23)) ∧
    goal (empty55 far) far same55 .completion [] = some (.outstanding same55.a.acts) ∧
    result (empty55 far) far same55 .completion [] = none := by
  repeat' first | apply And.intro | rfl

theorem anyLater (u : Moment) (late : last.through u = true) (g : Parts.Trigger) :
    goal (empty55 u) u same55 g [] = some (.outstanding same55.a.acts) := by
  have small : ∀ j ∈ same55.a.acts, j.mode = .abstain → j.units = 1 := by
    simp [same55]
  exact (noForcedDate u same55 g beginAt last ((suitable_iff _).mp rfl)
    small rfl rfl late).1


theorem witnessA :
    result (sample defT.a beginAt last last [doing defT.a middle B.object])
      last defT .completion [] = some (.silent last A,.restraint .completed) := by
  exact (eitherBan last defT beginAt middle last ((suitable_iff _).mp rfl)
    (by decide) rfl rfl rfl rfl rfl rfl A B (.inl rfl) rfl rfl rfl rfl (by decide)).1

theorem witnessB :
    result (sample defT.a beginAt last last [doing defT.a middle A.object])
      last defT .completion [] = some (.silent last B,.restraint .completed) := by
  exact (eitherBan last defT beginAt middle last ((suitable_iff _).mp rfl)
    (by decide) rfl rfl rfl rfl rfl rfl B A (.inr rfl) rfl rfl rfl rfl (by decide)).1

theorem useEquivalence :
    decideAt defK last [] (some (oneB,.completion)) = some (.decided .discharged) := by
  have miss : Missed last defK [] := ⟨by decide,by simp [Parts.line,Clock.timeline]⟩
  have bansOnly : Bans defK.a := by
    simp [Bans,defK,defT,Returned.Negative.terms,Returned.Negative.other,refrain]
  exact (paid_iff oneB last defK [] miss bansOnly rfl rfl).mpr ⟨A,rfl⟩




theorem challenge :
    progress defT.a gap last A = .incompleteData ∧
    progress defT.a {gap with deeds := [openShop 5 middle]} last A = .violation ∧
    inspect {gap with deeds := [openShop 5 middle]} last defT .completion [] = none ∧
    inspect {gap with deeds := [openShop 5 middle]} last express .completion [tellA] =
      some (.fixed (.regular tellA)) ∧
    result {gap with deeds := [openShop 5 middle]} last express .completion [tellA] =
      some (.regular tellA,.restraint .violation) ∧
    inspect oneB beginAt defT .first [] = inspect both beginAt defT .first [] ∧
    result both middle defT .first [] = result oneB middle defT .first [] ∧
    ask oneB last defT .first [] = some .discharged ∧ ask both last defT .first [] = none := by
  repeat' first | apply And.intro | rfl



theorem dutyIsNotPerformance :
    (Continues defT [] beginAt last [] ∧ ¬Mandate defT .completion [] beginAt last []) ∧
    Mandate express .completion [tellA] beginAt last [openShop 5 middle] ∧
    result oneA far express .completion [tellA] =
      some (.regular tellA,.restraint .violation) ∧
    ask oneA far express .completion [tellA] = none := by
  have units : ∀ j ∈ defT.a.acts, j.mode = .abstain → j.units = 1 := by
    simp [defT,Returned.Negative.terms,Returned.Negative.other,refrain]
  refine ⟨passiveForever defT .completion beginAt last ((suitable_iff _).mp rfl) units rfl rfl,
    ?_,rfl,rfl⟩
  apply (mandate_iff ..).mpr
  have pick : inspect oneA far express .completion [tellA] = some (.fixed (.regular tellA)) := rfl
  obtain ⟨old,_,w⟩ := (inspect_iff ..).mp pick
  refine ⟨⟨11,?_⟩,far,.regular tellA,old,w⟩
  intro n le
  have late : last.through ⟨n,0⟩ = true := (Moment.through_iff ..).mpr (.inl le)
  have seen : next.through ⟨n,0⟩ = true := Moment.inclusive (by decide) late
  have eq : Parts.line express ⟨n,0⟩ [tellA] = [tellA] := by
    simp [Parts.line,Clock.timeline,Clock.row,Clock.moment,tellA,Returned.Negative.tell,seen,
      Clock.add]
  have fr : Parts.Frame express ⟨n,0⟩ [tellA] :=
    ⟨old.1.1,old.1.2.1,old.1.2.2.1,Moment.inclusive (by decide) late,
     by rw [eq]; exact .cons _ _ .nil (by simp)⟩
  have b := (sampleValid ⟨n,0⟩ express beginAt last old.1.2.2.1 units rfl rfl late
    [openShop 5 middle] (.cons _ _ .nil (by simp))).1
  exact ⟨fr,b.2.1,b.2.2.1,units,b.2.2.2.2.1,old.2.2.2.2.2.1,b.2.2.2.2.2.2⟩

end Dogma.Alternative.Abstain.Trials
