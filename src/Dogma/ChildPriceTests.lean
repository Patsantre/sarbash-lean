import Dogma.ChildPriceReceipt



set_option autoImplicit false
namespace Dogma.Plural.Farm.ChildPrice.Tests
open Mandate (Cash)

def sale : Sale := ⟨10,20,21,100,.fatherSon,some ⟨1,0⟩,some ⟨2,0⟩⟩
def now : Moment := ⟨5,3⟩

def survey (s : Sale) (p : Seller) (a : Act) (v : Inquiry := .any) :=
  v.sources.map fun b => Survey.mk (question s p a) b ⟨2,0⟩ ⟨8,0⟩

def register (s : Sale) (rows : List Entry) : Inventory :=
  ⟨rows,survey s .son .accept ++ survey s .son .message ++
    survey s .father .accept ++ survey s .father .message⟩

def exampleCase (s : Sale) (p : Seller) (rs : List Entry := []) : Case :=
  ⟨s,p,.equal,register s rs⟩
def alone := exampleCase sale .son
def other := exampleCase sale .father
def parentPaid (n : Nat) := Choice.father n
def ask : Appearance.Request := ⟨100,17,⟨5,2⟩,⟨7,21,10,50,50⟩⟩

theorem bothDirections (p : Seller) (a : Act) :
    power sale p a alone.inventory now .legal = .no ∧
    power sale p a alone.inventory now = .no ∧
    external sale.file sale.farmer (sale.name p) = true ∧
    internal sale.file .holders (sale.name p) (sale.name p.other) = true := by
  have h : Adults sale now := (example_iff ..).mp rfl
  have k : ∀ j z, Complete alone.inventory .any (question sale j z) now := by
    intro j z
    apply (closed_iff ..).mp
    cases j <;> cases z <;> rfl
  have n : ∀ j z, NothingElse alone.inventory .any (question sale j z) now := by
    intro j z e m
    cases m
  obtain ⟨_,x,y,z⟩ := kinAlone sale now alone.inventory h k n p a
  exact ⟨y,z,x,(independent h p).2.1⟩

theorem sixty :
    sale.file = tractor ∧ portions alone = some (50,50) ∧
    demand alone ask = some (50,some 0) ∧
    pay alone (hand 60) = some ⟨50,50,50,10,50⟩ ∧
    pay other (parentPaid 60) = some ⟨50,50,50,10,50⟩ ∧
    pay alone (hand 60) = one none (hand 60) ∧
    pay alone (hand 100) = some ⟨50,50,50,50,50⟩ ∧
    statement .externalBasis .everyone none none (hand 60) = some ⟨50,0,0,60,100⟩ ∧
    pay (exampleCase {sale with price := 60} .son) (hand 60) = some ⟨30,30,30,30,30⟩ ∧
    pay (exampleCase {sale with price := 60} .father) (parentPaid 60) =
      some ⟨30,30,30,30,30⟩ ∧
    pay (exampleCase {sale with price := 120} .son) (hand 60) =
      some ⟨60,60,60,0,60⟩ := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    pay alone (hand 49) = some ⟨50,50,49,0,51⟩ ∧
    pay alone (hand 50) = some ⟨50,50,50,0,50⟩ ∧
    pay alone (hand 51) = some ⟨50,50,50,1,50⟩ ∧
    pay alone (hand 101) = some ⟨50,50,50,51,50⟩ ∧
    (pay alone (hand 101)).map (misdirected 100 101) = some 50 ∧
    pay alone (hand 0) = none ∧ pay alone (parentPaid 60) = none ∧
    pay alone {hand 60 with deal := 18} = none ∧
    pay {alone with rule := .incomplete} (hand 60) = none ∧
    pay (exampleCase {sale with price := 61} .son) (hand 60) = none ∧
    pay {alone with rule := Choice.one .externalBasis tractor .holders (split .proceeds)}
      (hand 60) = pay alone (hand 60) ∧
    pay {alone with rule := Choice.one .externalBasis tractor .holders Choice.switch}
      (hand 60) = some ⟨70,70,60,0,40⟩ := by
  repeat' first | apply And.intro | rfl

def incomplete : Case := {alone with inventory := ⟨[],survey sale .son .accept .legal⟩}

theorem openCases :
    power sale .son .accept incomplete.inventory now .legal = .no ∧
    power sale .son .accept incomplete.inventory now = .unknown ∧
    pay incomplete (hand 60) = none ∧ portions incomplete = some (50,50) ∧
    demand incomplete ask = some (50,none) ∧
    power sale .son .accept ⟨[],survey sale .son .message⟩ now = .unknown ∧
    power sale .son .accept ⟨[],survey sale .father .accept⟩ now = .unknown ∧
    power sale .son .accept ⟨[],survey {sale with price := 60} .son .accept⟩ now = .unknown ∧
    power sale .son .accept alone.inventory ⟨8,0⟩ = .no ∧
    power sale .son .accept alone.inventory ⟨8,1⟩ = .unknown ∧
    power sale .son .accept alone.inventory ⟨1,9⟩ = .unknown ∧
    power sale .son .accept alone.inventory ⟨2,0⟩ = .no ∧
    power {sale with childAdult := none} .son .accept alone.inventory now = .unknown ∧
    power {sale with parentAdult := none} .son .accept alone.inventory now = .unknown ∧
    power {sale with kin := .different} .son .accept alone.inventory now = .unknown ∧
    power {sale with kin := .unclear} .son .accept alone.inventory now = .unknown ∧
    matchesExample {sale with child := 20} now = false ∧
    matchesExample {sale with farmer := 21} now = false := by
  repeat' first | apply And.intro | rfl

def title (b : Basis) (a : Act) (x := letter) :=
  exampleCase sale .son [.title b a x]

theorem otherGrounds :
    power sale .son .accept (title .statute .accept).inventory now .legal = .yes ∧
    power sale .son .accept (title .contract .accept).inventory now .legal = .no ∧
    power sale .son .accept ⟨[.title .residual .accept letter],[]⟩ now = .yes ∧
    pay (title .contract .accept) (hand 60) = some ⟨50,100,60,0,40⟩ ∧
    pay (title .statute .message) (hand 60) = pay alone (hand 60) ∧
    pay (title .contract .accept {letter with paper := {letter.paper with which := 8}})
      (hand 60) = pay alone (hand 60) ∧
    pay (title .residual .accept {letter with endedAt := some now}) (hand 60) =
      pay alone (hand 60) ∧
    pay (exampleCase sale .father [.title .contract .accept letter]) (parentPaid 60) =
      pay other (parentPaid 60) ∧
    pay (exampleCase sale .father [.title .contract .accept
      {letter with paper := {letter.paper with who := 20, byWhom := 21}}]) (parentPaid 60) =
      some ⟨50,100,60,0,40⟩ := by
  repeat' first | apply And.intro | rfl

def paper : Writing :=
  ⟨⟨31,20,false,false,true,sale.route .father,21,20,⟨3,1⟩,[],some ⟨6,1⟩,true⟩,
    false,true,.yes,⟨4,2⟩⟩
def showCase (w : Writing) := exampleCase sale .son [.document w]
def accepts := showCase paper
def speaks := showCase {paper with message := true,grant := {paper.grant with forReceipt := false}}
def paidAt (t : Moment) := {hand 60 with time := t}
def full := some (Figures.mk 50 100 60 0 40)
def part := some (Figures.mk 50 50 50 10 50)

theorem separatePurposes :
    demand speaks ask = some (50,some 50) ∧ pay speaks (hand 60) = part ∧
    demand accepts ask = some (50,some 0) ∧ pay accepts (hand 60) = full ∧
    demand (showCase {paper with message := true}) ask = some (50,some 50) ∧
    pay (showCase {paper with message := true}) (hand 60) = full ∧
    pay accepts (hand 60) = one (some letter) (hand 60) ∧
    pay accepts (paidAt ⟨4,1⟩) = part ∧ pay accepts (paidAt ⟨4,2⟩) = full ∧
    pay accepts (paidAt ⟨4,3⟩) = full ∧ pay accepts (paidAt ⟨6,0⟩) = full ∧
    pay accepts (paidAt ⟨6,1⟩) = part ∧ pay accepts (paidAt ⟨6,2⟩) = part ∧
    pay (showCase {paper with signature := .no}) (hand 60) = part ∧
    pay (showCase {paper with signature := .unknown}) (hand 60) = none ∧
    power sale .son .accept (showCase {paper with signature := .conflict}).inventory now =
      .conflict ∧
    pay (showCase {paper with grant := {paper.grant with signatory := 21}}) (hand 60) = part ∧
    pay (showCase {paper with grant := {paper.grant with representative := 22}}) (hand 60) =
      part ∧
    pay (showCase {paper with grant := {paper.grant with debt := sale.route .son}})
      (hand 60) = part := by
  repeat' first | apply And.intro | rfl



theorem noPriority (r : Mandate.Use) :
    r ∈ Mandate.options (some letter) ⟨50,50⟩ (hand 60) ↔
    r.cash = hand 60 ∧ r.forSon ≤ 50 ∧ r.forFather ≤ 50 ∧
      r.forSon + r.forFather = 60 ∧ r.extra = 0 :=
  distribution (c := accepts) (x := 50) (y := 50) (b := true) (e := hand 60)
    (f := ⟨50,100,60,0,40⟩) ((portions_iff ..).mp rfl)
    ((established_iff ..).mp rfl) rfl rfl (some letter) rfl r

theorem alternatives :
    ⟨hand 60,10,50,0⟩ ∈ Mandate.options (some letter) ⟨50,50⟩ (hand 60) ∧
    ⟨hand 60,50,10,0⟩ ∈ Mandate.options (some letter) ⟨50,50⟩ (hand 60) ∧
    ⟨hand 60,0,60,0⟩ ∉ Mandate.options (some letter) ⟨50,50⟩ (hand 60) := by
  simp [noPriority]

def notice (method : Verification.Method) (delivered : Option Moment) : Dispatch :=
  ⟨31,⟨42,17,⟨5,1⟩,⟨20,10,21,7,method⟩⟩,delivered⟩
def response := notice .fromPrincipal (some now)
def display : Showing := ⟨paper,⟨4,3⟩,true,false,[],false,[response]⟩
def check (d : Dispatch) := pending accepts {display with answers := [d]} now

theorem noticeAndReceipt :
    pending accepts display ⟨5,2⟩ = true ∧ pending accepts display now = false ∧
    pending accepts display ⟨5,4⟩ = false ∧
    check (notice .fromPrincipal none) = true ∧
    check (notice .fromPrincipal (some ⟨5,0⟩)) = true ∧
    check (notice .sealed (some now)) = false ∧
    check (notice .selfReport (some now)) = true ∧
    check {response with document := 32} = true ∧
    check {response with sent := {response.sent with what :=
      {response.sent.what with addressedTo := 11}}} = true ∧
    pending accepts {display with direct := true} ⟨5,2⟩ = false ∧
    pending accepts {display with byContract := [21]} ⟨5,2⟩ = false ∧
    pending accepts {display with byContract := [22]} ⟨5,2⟩ = true ∧
    pending accepts {display with byLaw := true} ⟨5,2⟩ = false ∧
    Verification.personKnown (showing accepts {display with direct := true, identified := false}).p = false ∧
    pay accepts (paidAt ⟨5,2⟩) = full ∧ pay accepts (paidAt ⟨5,4⟩) = full ∧
    pay accepts (paidAt ⟨6,1⟩) = part := by
  repeat' first | apply And.intro | rfl

def send (n : Nat) : Cash := ⟨9,17,⟨5,5⟩,⟨8,21,20,.money 1,n⟩⟩
def relay (ys : List Cash) (t : Moment) := follow alone (hand 60) none ys t



theorem reachesFather :
    relay [send 10] ⟨5,4⟩ = some ⟨0,50,0⟩ ∧
    relay [send 10] ⟨5,5⟩ = some ⟨10,40,0⟩ ∧
    relay [send 4] ⟨5,5⟩ = some ⟨4,46,0⟩ ∧
    relay [{send 10 with what := {(send 10).what with forKey := 9}}] ⟨5,5⟩ =
      some ⟨0,50,0⟩ ∧
    relay [{send 10 with what := {(send 10).what with recipient := 23}}] ⟨5,5⟩ =
      some ⟨0,50,0⟩ ∧
    relay [send 11] ⟨5,5⟩ = none ∧
    relay [send 4,{send 6 with time := ⟨5,6⟩}] ⟨5,5⟩ = some ⟨4,46,0⟩ ∧
    relay [send 4,{send 6 with time := ⟨5,6⟩}] ⟨5,6⟩ = none ∧
    follow alone (hand 100) none [send 50] ⟨5,5⟩ = some ⟨50,0,0⟩ ∧
    follow accepts (hand 60) none [send 10] ⟨5,5⟩ = none := by
  repeat' first | apply And.intro | rfl

def withdrawn := {paper with grant := {paper.grant with expires := some now}}
def protectedCase (knows must : Bool) (later : List Cash := []) :=
  follow (showCase withdrawn) (hand 60) (some ⟨withdrawn,knows,must,false⟩) later ⟨5,5⟩


theorem former :
    established (showCase withdrawn) now .accept = some false ∧
    pay (showCase withdrawn) (hand 60) = part ∧
    protectedCase false false = some ⟨10,40,0⟩ ∧
    protectedCase true false = some ⟨0,50,0⟩ ∧
    protectedCase false true = some ⟨0,50,0⟩ ∧
    protectedCase false false [send 10] = some ⟨10,40,0⟩ ∧
    protectedCase false true [send 10] = some ⟨10,40,0⟩ ∧
    follow alone (hand 60) (some ⟨withdrawn,false,false,true⟩) [] now = none ∧
    follow (showCase withdrawn) (hand 60) (some ⟨paper,false,false,true⟩) [] now = none := by
  repeat' first | apply And.intro | rfl

theorem stillOpen :
    scenarios incomplete (hand 60) =
      [(false,⟨50,50,50,10,50⟩),(true,⟨50,100,60,0,40⟩)] ∧
    scenarios incomplete (hand 50) =
      [(false,⟨50,50,50,0,50⟩),(true,⟨50,100,50,0,50⟩)] ∧
    scenarios alone (hand 60) = [(false,⟨50,50,50,10,50⟩)] ∧
    scenarios accepts (hand 60) = [(true,⟨50,100,60,0,40⟩)] ∧
    scenarios (showCase {paper with signature := .conflict}) (hand 60) = [] ∧
    scenarios (exampleCase {sale with kin := .different} .son) (hand 60) = [] ∧
    demand incomplete {ask with what := {ask.what with represented := 0}} = some (50,some 0) := by
  repeat' first | apply And.intro | rfl



theorem sameAsFarm (i : Inventory) (e : Cash) (a : Mandate.Letter)
    (ok : established ⟨sale,.son,.equal,i⟩ e.time .accept = some (canReceive e.time a)) :
    pay ⟨sale,.son,.equal,i⟩ e = one a e := by
  have k : portions ⟨sale,.son,.equal,i⟩ = some (50,50) := by
    simpa only [portions] using sixty.2.1
  unfold pay
  rw [k,ok]
  change (if (!(tractor.route 10 21).direct e) = true then none
    else some (figures 100 e.what.units 50 50 (canReceive e.time a))) = _
  unfold one statement
  have x : due .externalBasis tractor .holders 21 none = some 50 := by decide
  have y : due .externalBasis tractor .holders 20 none = some 50 := by decide
  rw [x,y]
  cases canReceive e.time a <;> rfl

end Dogma.Plural.Farm.ChildPrice.Tests
