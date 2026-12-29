import Dogma.HeirBeforeBalance



set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
namespace Dogma.Personal.Transfer.Heirs.HeirBefore.Tests
open HeirPortion (Input)

def t (i : Nat) : Moment := ⟨3,i⟩
def terms : Replacement.Attributes := ⟨t 1,some 12,some 16⟩
def line (k n d : Nat) : History.Line := ⟨⟨loan k n,⟨0,1⟩,some (t d)⟩,terms⟩
def profile : Mortal.Profile := ⟨⟨false,false⟩,⟨false,false⟩⟩
def notice : Promise.Death.Notice := ⟨⟨9,0,t 4⟩,⟨.yes,.no,.no⟩,t 5⟩
def send (uid k fromId toId n i : Nat) : Item Delivery :=
  ⟨uid,11,t i,⟨k,fromId,toId,.money 1,n⟩⟩
def wire (uid n i : Nat) := send uid 100 2 1 n i
def estateOf (n used : Nat) : Survey :=
  ⟨⟨⟨9,0,4,t 7,t 8,true,n,used⟩,[⟨19,n⟩]⟩,n,.yes,t 12,t 13⟩
def forty := estateOf 40 0
def single (n : Nat) (cap : Option Nat := some 50) (prev : List (Item Delivery) := []) : Ticket :=
  let b := line 7 50 2
  let c : Promise.Cover :=
    ⟨{bank with scope := .specified 7, totalPaymentLimit := cap},.document 11,
      [b.source.debt],[11],⟨1,1⟩,0⟩
  ⟨⟨⟨c,b,none,1,notice,t 1,t 2,prev,[],[],.yes⟩,[],none⟩,profile,t 3,7,wire 171 n 3⟩
def early (s : Ticket) := redate s (t 2)
def titleAt (key units held i : Nat) : Transfer.Result :=
  ⟨held,{loan key units with creditor := 2},terms,t i⟩
def numbers (s : Ticket) :=
  (transfer s).map fun v => (v.2.successor.units,v.2.held,v.1.excessP)
def view (s : Ticket) (r := forty) (xs := ([] : List (Item Delivery))) :=
  (read s r xs).map fun y => (y.received,y.left,y.room,min y.left.p y.room)
def old (s : Ticket) (r := forty) :=
  HeirPortion.Dates.answer s.a s.shape (some (inventory s r)) s.time s.key s.pay
def nonePaid : Four := ⟨0,0,0,0⟩
def k (n i : Nat) := send (200+i) 7 4 1 n i
def p (n i : Nat) := send (200+i) 7 4 2 n i
def otherP (n i : Nat) := send (200+i) 8 4 2 n i

theorem singleHistory :
    (old (single 50)).title = none ∧ (old (early (single 50))).title = none ∧
    transfer (single 50) = some (⟨⟨0,0⟩,0,0⟩,titleAt 7 50 0 3) ∧
    transfer (early (single 50)) = transfer (single 50) ∧
    path (single 50) forty = some ⟨{loan 7 50 with creditor := 2},some 0,
      {loan 7 50 with creditor := 2, debtor := 4},40⟩ ∧
    path (early (single 50)) forty = some ⟨loan 7 50,none,
      {loan 7 50 with creditor := 2, debtor := 4},40⟩ ∧
    view (single 50) = some (nonePaid,⟨0,50,0,0⟩,40,40) ∧
    view (early (single 50)) = view (single 50) ∧
    view (single 50) forty [p 40 9] = some (⟨0,40,0,0⟩,⟨0,10,0,0⟩,0,0) ∧
    view (single 50) forty [p 41 9] = none ∧
    view (single 50) (estateOf 0 0) = some (nonePaid,⟨0,50,0,0⟩,0,0) := by
  repeat' first | apply And.intro | rfl

def d := send 170 7 0 1 5 0
def part := single 21 (some 20)
def credited := [k 7 9,p 6 10]
theorem partialCover :
    numbers part = some (20,30,1) ∧ numbers (early part) = numbers part ∧
    numbers (single 20 none) = some (20,30,0) ∧
    numbers (single 21 (some 20) [d]) = some (20,25,1) ∧
    numbers (single 51 (some 50) [d]) = some (45,0,6) ∧
    numbers (single 0) = none ∧ numbers (single 51 (some 0)) = none ∧
    view part = some (nonePaid,⟨30,20,0,0⟩,40,20) ∧
    view part forty credited = some (⟨7,6,0,0⟩,⟨23,14,0,0⟩,27,14) ∧
    view (early part) forty credited = view part forty credited ∧
    view part (estateOf 40 20) credited = some (⟨7,6,0,0⟩,⟨23,14,0,0⟩,7,7) ∧
    view part forty [p 20 9] = some (⟨0,20,0,0⟩,⟨30,0,0,0⟩,20,0) ∧
    view part forty [p 21 9] = none ∧ view part forty [k 31 9] = none := by
  repeat' first | apply And.intro | rfl



def seven := line 7 50 4
def eight := line 8 30 2
def d7 : Item Delivery := ⟨170,11,⟨1,1⟩,⟨7,0,1,.money 1,5⟩⟩
def d8 : Item Delivery := ⟨180,11,⟨1,0⟩,⟨8,0,1,.money 1,28⟩⟩
def first (n : Nat) := wire 181 n 3
def next := wire 171 3 5
def last := wire 172 41 6
def cover (spent : Nat) : Promise.Cover :=
  ⟨{bank with totalPaymentLimit := some 40},.series true true,
    [seven.source.debt,eight.source.debt],[11],⟨1,1⟩,spent⟩
def raw (n : Nat) (b := eight) (c := seven) : Input :=
  ⟨⟨cover 5,c,some b,1,notice,t 1,t 5,[d7],[(8,first n),(7,next)],[],.yes⟩,[d8],none⟩
def book (a : Input) := (fill a).getD a
def mixed (n : Nat) : Ticket := ⟨book (raw n),profile,t 6,7,last⟩
def late := mixed 2
def prior8 (n : Nat) := Single.record (Promise.Receipts.remaining eight.source 1 28) (first n) 2
def prior7 := Single.record (Promise.Receipts.remaining seven.source 1 5) next 3

theorem originalBook :
    fill (raw 2) = some late.a ∧ late.a.h.entries = [prior8 2,prior7] ∧
    (old late).barred = true ∧ (old late).request = none ∧ (old late).title = none ∧
    (old (early late)).title = none ∧
    audit late.a = true ∧ audit (early late).a = true ∧
    ask late.a = some ⟨1,2,100,7,.money 1,35⟩ ∧
    transfer late = some (⟨⟨7,0⟩,0,6⟩,titleAt 7 35 7 6) ∧
    transfer (early late) = transfer late ∧
    transfer (mixed 5) = transfer late ∧
    inspect late forty (prior8 2) = some ⟨{loan 8 2 with creditor := 2},some 0,
      {loan 8 2 with creditor := 2, debtor := 4},2⟩ ∧
    inspect (early late) forty (prior8 2) = some ⟨loan 8 2,none,
      {loan 8 2 with creditor := 2, debtor := 4},2⟩ ∧
    inspect late forty prior7 = some ⟨loan 7 3,none,
      {loan 7 3 with creditor := 2, debtor := 4},3⟩ ∧
    view late = some (nonePaid,⟨7,38,0,2⟩,40,38) ∧
    view (early late) = view late := by
  repeat' first | apply And.intro | rfl

def startAt (s : Ticket) (m : Moment) : Ticket :=
  {s with a := {s.a with h := {s.a.h with start := m}}}

theorem anyOpening (m : Moment) : ¬ HeirPortion.Dates.Valid (startAt late m).a := by
  intro h
  have bad := oldBarrier _ [] (prior8 2) [prior7] h rfl
  exact Bool.noConfusion (show false = true from bad)



def shared := startAt (early late) (t 2)
theorem overlap :
    HeirPortion.Dates.audit shared.a = true ∧ audit shared.a = true ∧
    (old shared).title = transfer shared ∧ transfer shared = transfer late ∧
    (old shared).detail = none ∧ view shared = view late := by
  repeat' first | apply And.intro | rfl

def statement := [k 2 9,p 4 10,otherP 1 11]
def report : Report :=
  ⟨⟨⟨7,0⟩,0,6⟩,titleAt 7 35 7 6,
    ⟨loan 7 35,none,{loan 7 35 with creditor := 2, debtor := 4},35⟩,
    ⟨2,4,0,1⟩,⟨5,34,0,1⟩,31⟩

theorem jointCash :
    read late (estateOf 40 2) statement = some report ∧
    read (early late) (estateOf 40 2) statement = some report ∧
    allow report ⟨5,25,0,1⟩ = true ∧ allow report ⟨5,26,0,1⟩ = false ∧
    allow report ⟨0,30,0,1⟩ = true ∧ allow report ⟨0,31,0,1⟩ = false ∧
    allow report ⟨0,0,0,2⟩ = false ∧ allow report ⟨6,0,0,0⟩ = false ∧
    allow report report.left = false ∧
    (read late (estateOf 48 2) statement).map (fun y => allow y y.left) = some false ∧
    (read late (estateOf 49 2) statement).map (fun y => allow y y.left) = some true := by
  repeat' first | apply And.intro | rfl

def grant (a : Mortal.Assent) : Survey := {forty with row := {forty.row with grant := a}}
def changedNotice (s : Ticket) (m : Promise.Death.Notice) : Ticket :=
  {s with a := {s.a with h := {s.a.h with notice := m}}}


theorem dates :
    view part {forty with asOf := t 6} = none ∧
    path part {forty with asOf := t 7, seen := t 7} = none ∧
    path part {forty with asOf := t 7, seen := t 8} = path part forty ∧
    path part (grant {forty.row.grant with date := t 4}) = none ∧
    (path (early part) (grant {forty.row.grant with date := t 4})).map Passage.whenPaid =
      some none ∧
    path part (grant {forty.row.grant with known := t 14}) = none ∧
    path part (grant {forty.row.grant with accepted := false}) = none ∧
    path part (grant {forty.row.grant with estate := 8}) = none ∧
    path part (grant {forty.row.grant with heir := 2}) = none ∧
    path part {forty with complete := .unknown} = none ∧
    path part {forty with total := 41} = none ∧
    path part {forty with row := {forty.row with assets := [⟨19,20⟩,⟨19,20⟩]}} = none ∧
    path (changedNotice part {notice with learned := t 14}) forty = none ∧
    path (changedNotice part {notice with learned := t 3}) forty = none ∧
    path (changedNotice part {notice with proof := ⟨.unknown,.no,.no⟩}) forty = none ∧
    path (changedNotice part {notice with event := {notice.event with who := 3}}) forty = none ∧
    path {part with shape := {profile with debtor := ⟨true,false⟩}} forty = none ∧
    transfer (redate part (t 3)) = transfer part ∧ path (redate part (t 3)) forty = none ∧
    transfer (redate late (t 3)) = transfer late ∧ path (redate late (t 3)) forty = none ∧
    view (redate late (t 5)) = none ∧ numbers {part with time := t 2} = none := by
  repeat' first | apply And.intro | rfl



def inflated := {late.a with h := {late.a.h with
  cover := cover 8, entries := [{prior8 2 with attributed := 5},prior7]}}
def reused := book {(raw 2) with h := {(raw 2).h with
  book := [(8,first 2),(7,{next with uid := 181})]}}
def intermediate := {raw 2 with h := {(raw 2).h with direct := [{d7 with time := t 3}]}}
def lateD := single 21 (some 20) [{d with time := t 2}]
def beforeOpening := {part with a := {part.a with h := {part.a.h with direct := [d]}}}

theorem attacks :


    (fill intermediate).isSome = true ∧ audit (book intermediate) = false ∧
    transfer lateD = none ∧ numbers beforeOpening = some (20,25,1) ∧
    audit inflated = false ∧ audit reused = false ∧
    inspect late forty {prior8 2 with attributed := 5} = none ∧
    inspect late forty {prior8 2 with basis := 101} = none ∧
    inspect (redate late (t 3)) forty (prior8 2) = none ∧
    audit {late.a with h := {late.a.h with cover := cover 6}} = false ∧
    audit (book (raw 2 (line 8 30 3))) = false ∧
    audit (book (raw 2 eight (line 7 50 5))) = false ∧
    audit (startAt late (t 3)).a = false ∧
    transfer {late with pay := {last with uid := 181}} = none ∧
    transfer {late with pay := {last with uid := 180}} = none ∧
    transfer {late with pay := {last with time := t 5}} = none ∧
    transfer {late with pay := {last with deal := 12}} = none ∧
    transfer {late with key := 8} = none ∧
    transfer {late with pay := send 172 100 2 4 41 6} = none ∧
    view late forty [k 1 9,{p 1 10 with uid := (k 1 9).uid}] = none ∧
    view late forty [{p 1 9 with uid := 181}] = none ∧
    view late forty [{p 1 9 with uid := 172}] = none ∧
    view late forty [{p 1 9 with uid := 180}] = none ∧
    view late forty [p 1 6] = none ∧ view late forty [p 1 13] = none ∧
    view late forty [send 210 8 4 1 1 9] = none ∧
    view late forty [send 211 9 4 2 1 9] = none ∧
    view late forty [send 212 7 0 2 1 9] = none ∧
    view late forty [p 38 9,otherP 2 10,k 1 11] = none ∧
    view late forty [p 38 9,otherP 2 10] =
      some (⟨0,38,0,2⟩,⟨7,0,0,0⟩,0,0) := by
  repeat' first | apply And.intro | rfl



theorem reachable (n : Nat) :
    Describes late (estateOf 40 2) statement report ∧
    Describes (early late) (estateOf 40 2) statement report ∧
    ((∃ a b, allow report ⟨0,a,0,b⟩ = true ∧ a+b = n) ↔ n ≤ 31) :=
  ⟨(read_iff ..).mp jointCash.1,(read_iff ..).mp jointCash.2.1,surety_iff report n⟩



theorem positions (i : Nat) :
    (∃ y, read (redate late (t i)) (estateOf 40 2) statement = some y) ↔
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by
  rw [date_iff _ _ _ _ _ jointCash.1]
  have main (j : Nat) : Prior late.a.h (t j) := by
    refine ⟨rfl,rfl,?_⟩
    change ∀ e ∈ [d7], e.time.earlier (t j) = true
    intro e h; have e7 : e = d7 := by simpa using h
    rw [e7]; rfl
  have two (j : Nat) (b) (l : late.a.h.second = some b) :
      Prior (HeirPortion.other late.a b) (t j) := by
    change some eight = some b at l
    cases l
    refine ⟨rfl,rfl,?_⟩
    change ∀ e ∈ [d8], e.time.earlier (t j) = true
    intro e h; have e8 : e = d8 := by simpa using h
    rw [e8]; rfl
  rw [Calendar,and_iff_right (main i),and_iff_right (two i)]
  change ((t i).through (t 5) = true ∧ (t i).earlier (t 7) = true ∧
    ∀ e ∈ [last,first 2,next], e.time ≠ t i) ↔ _
  simp [Moment.through_iff,Moment.before_iff,last,first,next,wire,send,t]
  omega

end Dogma.Personal.Transfer.Heirs.HeirBefore.Tests
