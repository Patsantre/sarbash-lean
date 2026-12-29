import Dogma.PactDeadlineHistory




set_option autoImplicit false
namespace Dogma.PactDeadline.Tests
open Cession Cession.Votes Cession.Votes.PactQuorum
open Plural.Active (Letter Wire Tape)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

def cut : Moment := ⟨6,7⟩
def x : Target :=
  ⟨650,⟨71,311,63,8,1,5,⟨6,3⟩⟩,
    ⟨⟨63,311,202,.agreement,8,1,.doAct,.money 1,90⟩,.ordinary,⟨⟨6,4⟩,none,none⟩⟩,90⟩
def solo : Quota := {required := [2]}
def pair : Quota := {required := [3,4]}
def pact : Coalitions.Pact := ⟨x,⟨6,0⟩,true,[solo,pair]⟩
def plan (c : Limit) (order := false) : Plan := ⟨some ⟨pact,c,order⟩,.byPact⟩
def deadline := Limit.through ⟨6,2⟩
def short := plan deadline
def usual := plan .atMove
def strict := plan (.before ⟨6,3⟩)
def ordered := plan deadline true

def vote (p i : Nat) : Mark := ⟨x,.vote,p,⟨6,i⟩⟩
def give : Mark := ⟨x,.give,1,⟨6,3⟩⟩
def take : Mark := ⟨x,.take,5,⟨6,3⟩⟩
def raw (inside : Bool) (s : List Mark) : Dossier :=
  {x := x, xs := if inside then [1,2,3,4,5] else [1,2,3,4], marks := give :: take :: s}
def dated (inside : Bool) (n : Nat) := raw inside [vote 3 1,vote 4 n]



theorem timeBlind (a t) :
    Coalitions.evaluate (dated false 2) a t = Coalitions.evaluate (dated false 3) a t := by
  apply oldStable (dated false 3) (dated false 2).marks
  intro role p
  simp [Witness,dated,raw,give,take,vote,x]

theorem noEarlierDeadline :
    ¬ ∃ a, ∀ i, Coalitions.evaluate (dated false i) a cut = some true ↔ i ≤ 2 := by
  rintro ⟨a,h⟩
  have early := (h 2).mpr (Nat.le_refl _)
  rw [timeBlind a cut] at early
  exact (by decide : ¬ 3 ≤ 2) ((h 3).mp early)

theorem background (inside s) : Rest (raw inside s) cut := by
  refine ⟨rfl,?_,Nat.succ_pos 89,rfl,rfl,rfl,rfl,rfl,rfl,?_,Nat.succ_pos 89,
    Nat.le_refl 90,.inl rfl,.inl rfl,rfl⟩
  · change Matches x.right x.move
    unfold Matches
    decide
  · exact (Votes.permission_iff ..).mpr (.inr ⟨rfl,rfl,.inr rfl⟩)

def sufficient (inside c s) :=
  let yesAt := Voted (raw inside s) c
  yesAt 2 ∨ yesAt 3 ∧ yesAt 4

theorem formula (inside c s) :
    evaluate (raw inside s) (plan c) cut = .decided true ↔ sufficient inside c s := by
  have g : Governs (raw inside s) (plan c) ⟨pact,c,false⟩ := ⟨rfl,rfl,rfl,rfl⟩
  have p : Panel (raw inside s) := (panel_iff ..).mp (by cases inside <;> rfl)
  have w : Sound (raw inside s) ⟨pact,c,false⟩ :=
    (sound_iff ..).mp (by cases inside <;> rfl)
  rw [governs_iff g,and_iff_right p,and_iff_right w,and_iff_right (background inside s)]
  simp [Backing,pact,solo,pair,PactQuorum.Support,zero,sufficient]

theorem earlierDeadline (inside : Bool) (n : Nat) :
    evaluate (dated inside n) short cut = .decided true ↔ n ≤ 2 := by
  rw [dated,short,formula]
  simp [sufficient,Voted,Timely,By,deadline,raw,give,take,vote,x]
  <;> omega

theorem inclusiveMove (inside : Bool) (n : Nat) :
    evaluate (dated inside n) usual cut = .decided true ↔ n ≤ 3 := by
  rw [dated,usual,formula]
  simp [sufficient,Voted,Timely,By,raw,give,take,vote,x]

theorem strictMove (inside : Bool) (n : Nat) :
    evaluate (dated inside n) strict cut = .decided true ↔ n < 3 := by
  rw [dated,strict,formula]
  simp [sufficient,Voted,Timely,By,raw,give,take,vote,x]
  <;> omega



theorem boundaries :
    Coalitions.evaluate (dated false 2) (some pact) cut = some true ∧
    Coalitions.evaluate (dated false 3) (some pact) cut = some true ∧
    Coalitions.evaluate (dated true 2) (some pact) cut = none ∧
    evaluate (dated false 2) short cut = .decided true ∧
    evaluate (dated false 3) short cut = .decided false ∧
    evaluate (dated true 2) short cut = .decided true ∧
    evaluate (dated true 3) short cut = .decided false ∧
    evaluate (dated true 3) usual cut = .decided true ∧
    evaluate (dated true 3) strict cut = .decided false ∧
    evaluate (dated true 2) (plan (.through ⟨6,1⟩)) cut = .decided false ∧
    evaluate (dated true 4) (plan (.through ⟨6,7⟩)) cut = .decided false ∧
    evaluate (dated true 2) short ⟨6,2⟩ = .decided false ∧
    evaluate (dated true 2) short ⟨6,3⟩ = .decided true := by
  repeat' first | apply And.intro | rfl

def applyTerms (s : List Mark) (a : Coalitions.Pact) (c := deadline) (seq := false) :=
  evaluate (raw true s) ⟨some ⟨a,c,seq⟩,.byPact⟩ cut

theorem agreedOrder (inside : Bool) (i j : Nat) :
    evaluate (raw inside [vote 3 i,vote 4 j]) ordered cut = .decided true ↔
      i < j ∧ j ≤ 2 := by
  let d := raw inside [vote 3 i,vote 4 j]
  have g : Governs d ordered ⟨pact,deadline,true⟩ := ⟨rfl,rfl,rfl,rfl⟩
  have p : Panel d := (panel_iff ..).mp (by cases inside <;> rfl)
  have w : Sound d ⟨pact,deadline,true⟩ :=
    (sound_iff ..).mp (by cases inside <;> rfl)
  have rest : Rest d cut := background _ _
  change evaluate d ordered cut = .decided true ↔ _
  rw [governs_iff g,and_iff_right p,and_iff_right w,and_iff_right rest]
  simp [Backing,pact,solo,pair,PactQuorum.Support,zero,Sequence,Voted,Timely,
    By,deadline,d,raw,give,take,vote,x]
  <;> omega

theorem sequenceChecks :
    evaluate (dated true 2) ordered cut = .decided true ∧
    evaluate (dated true 1) ordered cut = .decided false ∧
    evaluate (dated true 1) short cut = .decided true ∧
    evaluate (raw true [vote 4 1,vote 3 2]) ordered cut = .decided false ∧
    evaluate (raw true [vote 4 2,vote 3 1]) ordered cut = .decided true ∧
    evaluate (raw true [vote 4 1,vote 3 2,vote 2 2]) ordered cut = .decided true ∧
    evaluate (raw true [vote 3 2,vote 4 1,vote 4 3]) ordered cut = .decided false ∧
    evaluate (raw true [vote 3 2,vote 4 1,vote 4 3]) (plan .atMove true) cut = .decided true ∧
    applyTerms [vote 3 1,vote 4 0,vote 4 3,vote 5 2]
      {pact with choices := [{required := [3,4,5]}]} .atMove true = .decided false := by
  repeat' first | apply And.intro | rfl

def free : Plan := ⟨some ⟨{pact with choices := [{}]},deadline,false⟩,.byPact⟩
def special (s : List Mark) : Dossier :=
  {raw true s with background := ⟨{byLaw := true},rfl,rfl⟩}
def banned (s : List Mark) : Dossier :=
  {raw true s with background := ⟨{ban := true},rfl,rfl⟩}
def allFour := [vote 2 1,vote 3 1,vote 4 2,vote 5 3]

theorem statutory :
    evaluate (raw true []) free cut = .decided true ∧
    evaluate (banned []) free cut = .decided false ∧
    evaluate (banned []) {} cut = .decided false ∧
    evaluate (banned (vote 8 2 :: allFour)) short cut = .decided false ∧
    evaluate (special [vote 2 1]) short cut = .decided false ∧
    evaluate (special [vote 2 1,vote 8 3]) short cut = .decided true ∧
    evaluate (special [vote 2 1,vote 8 4]) short cut = .decided false ∧
    evaluate (special [vote 2 3,vote 8 2]) short cut = .decided false ∧
    evaluate {raw true [] with marks := [give,vote 5 1]} free cut = .decided false ∧
    evaluate {raw true [] with marks := [take,vote 1 1]} free cut = .decided false := by
  repeat' first | apply And.intro | rfl

theorem fallback :
    evaluate (raw false [vote 2 1]) {} cut = .decided false ∧
    evaluate (raw false [vote 2 1,vote 3 1,vote 4 3]) {} cut = .decided true ∧
    evaluate (raw true allFour) {} cut = .unresolved ∧
    evaluate (raw true allFour) {inside := .extendDefault} cut = .decided true ∧
    evaluate (raw true [vote 2 1,vote 3 1,vote 4 3]) {inside := .extendDefault} cut =
      .decided false ∧
    applyTerms [vote 2 1] {pact with effective := false} = .unresolved ∧
    applyTerms [vote 2 1] {pact with since := ⟨6,4⟩} = .unresolved ∧
    applyTerms [vote 2 1] {pact with target := {x with paper := 651}} = .unresolved ∧
    evaluate (raw false [vote 2 1,vote 3 1,vote 4 3])
      ⟨some ⟨{pact with effective := false},deadline,true⟩,.byPact⟩ cut = .decided true := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    evaluate (raw true [vote 1 2,vote 3 1,vote 3 1,vote 5 1,vote 8 1]) short cut =
      .decided false ∧
    evaluate (raw true [vote 3 1,{vote 4 2 with target := {x with paper := 651}}]) short cut =
      .decided false ∧
    evaluate (raw true [vote 3 1,{vote 4 2 with target := {x with amount := 89}}]) short cut =
      .decided false ∧
    evaluate (raw true [vote 3 1,{vote 4 2 with role := .take}]) short cut = .decided false ∧
    evaluate {raw true [vote 2 1] with xs := [1,2,3,4,5,5]} short cut = .invalid ∧
    evaluate {raw true [vote 2 1] with xs := [1,2,3,4,5,8]} short cut = .invalid ∧
    applyTerms allFour {pact with choices := []} = .invalid ∧
    applyTerms allFour {pact with choices := [solo,{required := [3,3]}]} = .invalid ∧
    applyTerms allFour {pact with choices := [solo,{required := [3,8]}]} = .invalid ∧
    applyTerms allFour {pact with choices := [solo,{required := [1]}]} = .invalid ∧
    applyTerms [vote 3 1] {pact with choices := [pair,pair]} = .decided false ∧
    applyTerms [vote 3 1,vote 3 2] {pact with choices := [{total := 2}]} = .decided false ∧
    applyTerms [vote 3 1,vote 4 2] {pact with choices := [{total := 2}]} = .decided true ∧
    applyTerms [vote 3 1,vote 4 3] {pact with choices := [{total := 2}]} = .decided false ∧
    applyTerms [] {pact with choices := [{required := [5]}]} = .decided false ∧
    applyTerms [vote 5 2] {pact with choices := [{required := [5]}]} = .decided true := by
  repeat' first | apply And.intro | rfl

def people : List Person := [5,2,3,4]

theorem holders (inside s p) : Holder (raw inside s) p ↔ p ∈ people := by
  cases inside <;> by_cases h : p = 1 <;> simp [Holder,people,raw,x,h]
  <;> simp [or_assoc,or_comm,or_left_comm]

theorem moved_iff (inside c s) :
    Moved (raw inside s) (plan c) cut ↔ sufficient inside c s := by
  have full : PartnerPact.Full (raw inside s).x.right (raw inside s).x.move
      (bargain (raw inside s).x (raw inside s).marks) :=
    ⟨rfl,rfl,by change 5 ≠ 8; decide⟩
  have many : 2 ≤ (layout (raw inside s)).xs.length := by
    cases inside <;> change 2 ≤ 4 <;> decide
  rw [Moved,and_iff_right many,and_iff_right full,← passed,formula]

theorem fromVotes (inside c s f) :
    transfer (raw inside s) (plan c) cut = some f ↔ sufficient inside c s ∧
    f = current (raw false []) := by
  rw [transfer_iff,moved_iff]
  cases inside <;> rfl

theorem whole (inside c s) (votes : sufficient inside c s) (p) :
    Plural.Active.ceiling (current (raw inside s)).debt 8 p = some 90 ↔ p ∈ people :=
  (PactDeadline.ceiling_iff ((moved_iff ..).mpr votes) p).trans (holders ..)

def letter (k : Person) : Letter := ⟨81,311,⟨6,5⟩,⟨63,k,8⟩⟩
def pay (k n : Nat) : Wire := ⟨82,311,⟨6,6⟩,⟨63,8,k,.money 1,n⟩⟩
def tape (k n : Nat) : Tape := ⟨[letter k],[pay k n]⟩

theorem presented (inside s k n) (i : k ∈ people) (pos : 0 < n) :
    Presented (layout (raw inside s)) (letter k) (pay k n) cut :=
  ⟨(layoutHolder ..).mpr ((holders ..).mpr i),rfl,rfl,rfl,⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,pos⟩,
    ⟨by change 81 ≠ 71; decide,by change 82 ≠ 71; decide,by change 81 ≠ 82; decide⟩,
    rfl,rfl,rfl,rfl⟩

theorem historyFromVotes (inside c s k n) (i : k ∈ people) (pos : 0 < n) (u v z) :
    book (raw inside s) (plan c) u v (tape k n) cut = some z ↔
    sufficient inside c s ∧ z = ⟨90 - n,[(k,min 90 n)],n - 90⟩ := by
  rw [tape,receipt_iff _ _ _ _ _ _ _ _ (presented inside s k n i pos),moved_iff]
  rfl

theorem paymentFromVotes (inside c s k n) (i : k ∈ people) (pos : 0 < n) (u v p y) :
    view (raw inside s) (plan c) u v (tape k n) cut p = some y ↔
      sufficient inside c s ∧ p ∈ people ∧
      y = (if 90 ≤ n then .closed else .ready (90 - n) (k == p) (.only k)) := by
  rw [tape,payment_iff _ _ _ _ _ _ _ _ _ (presented inside s k n i pos),moved_iff,holders]
  rfl

def left := [vote 2 1]
def right := [vote 3 1,vote 4 2]
def both := left ++ right
def extra : Tape := ⟨[letter 5],[pay 5 90,{pay 4 1 with uid := 83,time := cut}]⟩
def account (s q) := book (raw true s) short .fixed .all q cut
def look (s q p) := view (raw true s) short .fixed .all q cut p


theorem twoCoalitions :
    PactQuorum.Support (Voted (raw true both) deadline) [2,3,4,5] solo ∧
    PactQuorum.Support (Voted (raw true both) deadline) [2,3,4,5] pair ∧
    transfer (raw true both) short cut = some (current (raw false [])) ∧
    (current (raw true both)).debt.file.group.holders.ids = people := by
  have e (q : Quota) (h : wellFormed [2,3,4,5] q = true)
      (b : tally (voted (raw true both) deadline) [2,3,4,5] q = true) :=
    (tally_iff (voted_iff (raw true both) deadline)
      ((Many.distinct_iff [2,3,4,5]).mp (by decide)) ((wellFormed_iff ..).mp h)).mp b
  exact ⟨e solo rfl rfl,e pair rfl rfl,rfl,rfl⟩



theorem replay :
    let run := fun (ps : List Person) (q : Tape) =>
      book (raw false (ps.map fun p => vote p 1)) usual .fixed .all q cut
    run [2] (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    run [3,4] (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    run [2,3,4] (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    run [2,3,4] extra = some ⟨0,[(5,90)],1⟩ ∧
    run [2,3,4] (tape 5 89) = some ⟨1,[(5,89)],0⟩ := by
  repeat' first | apply And.intro | rfl

theorem paidOnce :
    account left (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    account right (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    account both (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    account both extra = some ⟨0,[(5,90)],1⟩ ∧
    account both (tape 5 89) = some ⟨1,[(5,89)],0⟩ ∧
    account both (tape 5 91) = some ⟨0,[(5,90)],1⟩ ∧
    account [vote 3 1,vote 4 3] (tape 5 90) = none ∧
    account [vote 2 1,vote 3 1,vote 4 3] (tape 5 90) = some ⟨0,[(5,90)],0⟩ ∧
    book (raw true both) ordered .fixed .all extra cut = some ⟨0,[(5,90)],1⟩ ∧
    book (raw false both) usual .fixed .all extra cut = some ⟨0,[(5,90)],1⟩ := by
  repeat' first | apply And.intro | rfl

theorem released (p) : look both (tape 5 90) p = some .closed ↔ p ∈ people :=
  (allClosed (d := raw true both) (r := short) (q := tape 5 90) (t := cut)
    (u := .fixed) (v := .all) (p := 5) rfl p).trans (holders ..)

theorem oneChange :
    look both (tape 5 89) 4 = some (.ready 1 false (.only 5)) ∧
    look both (tape 5 90) 4 = some .closed ∧
    look both (tape 5 90) 1 = none ∧
    look both ⟨[letter 5],[{pay 5 90 with deal := 312}]⟩ 4 =
      some (.ready 90 false (.only 5)) ∧
    look both ⟨[letter 5],[{pay 5 90 with time := ⟨6,3⟩}]⟩ 4 = none ∧
    look both ⟨[letter 5],[pay 2 90]⟩ 4 = some (.ready 90 false (.only 5)) ∧
    view (raw true both) short .acceptance .all ⟨[letter 5],[pay 2 90]⟩ cut 4 = some .closed ∧
    view (raw true both) short .fixed .all (tape 5 90) ⟨6,3⟩ 5 = some (.deferred 90) ∧
    view (raw true both) short .fixed .all (tape 5 90) ⟨6,4⟩ 5 = some (.ready 90 false .choice) ∧
    view (raw true both) short .fixed .all (tape 5 90) ⟨6,5⟩ 5 =
      some (.ready 90 true (.only 5)) := by
  repeat' first | apply And.intro | rfl



def retarget (buyer payer : Person) : Target :=
  {x with move := {x.move with next := buyer, debtor := payer},
          right := {x.right with b := {x.right.b with debtor := payer}}}
def insideCase (z : Target) (xs : List Person) (s : List Mark) : Dossier :=
  {x := z, xs := xs, marks := {give with target := z} ::
    {take with target := z, person := z.move.next} :: s.map (fun m => {m with target := z})}
def terms (z : Target) : Plan := ⟨some ⟨{pact with target := z},deadline,false⟩,.byPact⟩
def inner (s) := insideCase (retarget 8 5) [1,2,3,4,8] s
def toVoter (s) := insideCase (retarget 2 8) [1,2,3,4] s

theorem pinned :
    evaluate (inner right) (terms (retarget 8 5)) cut = .decided true ∧
    evaluate (inner [vote 3 1,vote 4 3]) (terms (retarget 8 5)) cut = .decided false ∧
    book (inner both) (terms (retarget 8 5)) .fixed .all
      ⟨[⟨81,311,⟨6,5⟩,⟨63,8,5⟩⟩],[⟨82,311,⟨6,6⟩,⟨63,5,8,.money 1,90⟩⟩]⟩ cut =
        some ⟨0,[(8,90)],0⟩ ∧
    evaluate (toVoter []) (terms (retarget 2 8)) cut = .decided false ∧
    evaluate (toVoter left) (terms (retarget 2 8)) cut = .decided true ∧
    evaluate (toVoter right) (terms (retarget 2 8)) cut = .decided true ∧
    book (toVoter both) (terms (retarget 2 8)) .fixed .all (tape 2 90) cut =
      some ⟨0,[(2,90)],0⟩ ∧
    evaluate {raw true [] with xs := [1,5]} free cut = .decided true ∧
    transfer {raw true [] with xs := [1,5]} free cut = none := by
  repeat' first | apply And.intro | rfl

end Dogma.PactDeadline.Tests
