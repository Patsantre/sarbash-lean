import Dogma.DocumentPortionBridge
import Dogma.OriginalReceiptTests

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Dogma.Personal.DocumentPortion.Tests
open Transfer Transfer.SuretyOutcome
open OriginalReceipt (Duty Report)
open OriginalReceipt.Tests (limited excess beforePay mandate)
open Papers.Listing (Sheet Status Viewpoint)
open Papers.Listing.Tests (second more mine all)
def leaf := Papers.Listing.Tests.first
open Papers.Listing.Bundle.Tests (packet box)
open Exceptions (pd kp)

def cash (k n : Nat) (uid := 51) (t := Moment.mk 1 2) : MoneyEvent :=
  ⟨uid,11,t,⟨k,2,1,.money 1,n⟩⟩
def earlier (k : Key) (id := 100) : Tender := ⟨id,cash k 5⟩
def side (independent : Bool) : Side :=
  ⟨loan 8 80,limited.terms,excess.birth,[],
   if independent then some {limited.i with id := 101, scope := .specified 8} else none⟩

def now := excess.actual.time
def file (ts : List Tender) (independent := false) (n := 62) (amount := 41) : Input :=
  let c := if independent then {limited with i := {limited.i with scope := .specified 7}} else limited
  ⟨c,{excess with
       previous := [{beforePay n with time := ⟨1,1⟩}],
       actual := {excess.actual with what := {excess.actual.what with units := amount}},
       cut := now},some (side independent),ts,.yes⟩

def onSeven := file [earlier 7]
def onEight := file [earlier 8]
def individual := file [earlier 8 101] true
def totals (x : Input) :=
  (transfer x).map fun (rs,z) =>
    (moved x.c rs,spent x.c rs,z.successor.units,z.held,x.a.actual.what.units - z.successor.units)

theorem twoDebts :
    onSeven.a.actual = excess.actual ∧ onEight.a.actual = excess.actual ∧
    individual.a.actual = excess.actual ∧
    totals onSeven = some (5,5,33,0,8) ∧
    totals onEight = some (0,5,35,3,6) ∧
    totals individual = some (0,0,38,0,3) ∧
    totals (file [earlier 7] true) = some (5,5,33,0,8) ∧
    totals (file [earlier 7] false 62 35) = some (5,5,33,0,2) ∧
    totals (file [earlier 8] false 62 35) = some (0,5,35,3,0) ∧
    totals (file [earlier 8 101] true 62 35) = some (0,0,35,3,0) ∧
    totals (file [earlier 7] false 1) = some (5,5,35,59,6) ∧
    totals (file [earlier 8] false 1) = some (0,5,35,64,6) ∧
    totals (file [earlier 8 101] true 1) = some (0,0,40,59,1) := by
  repeat' first | apply And.intro | rfl

def later : Tender := ⟨100,cash 8 4 52 ⟨2,0⟩⟩
def shortSide : Side := {side false with debt := loan 8 3}
def beforeD := {onSeven with a := {onSeven.a with previous := [beforePay 62]}}
def over := {onEight with other := some shortSide}

theorem paths :
    totals (file [earlier 7,later]) = some (5,9,31,2,10) ∧
    totals beforeD = some (5,5,33,0,8) ∧
    totals over = some (0,3,37,1,4) ∧
    book over = some [⟨100,cash 8 5,3⟩] ∧
    totals {onEight with other := some {side false with previous :=
      [⟨80,11,⟨1,1⟩,⟨8,0,1,.money 1,78⟩⟩]}} = some (0,2,38,0,3) ∧
    totals (file [earlier 7] false 94) = some (5,5,1,0,40) ∧
    book (file [earlier 7] false 95) = some [⟨100,cash 7 5,5⟩] ∧
    totals (file [earlier 7] false 95) = none ∧
    book (file [⟨100,cash 8 40⟩]) = some [⟨100,cash 8 40,40⟩] ∧
    totals (file [⟨100,cash 8 40⟩]) = none ∧
    totals (file [⟨101,cash 8 40⟩] true) = some (0,0,38,0,3) := by
  repeat' first | apply And.intro | rfl

def invalid (e : MoneyEvent) := book (file [⟨100,e⟩])

theorem reject :
    book {onSeven with complete := .unknown} = none ∧
    book {onSeven with a := {onSeven.a with complete := .unknown}} = none ∧
    book (file [earlier 7 101]) = none ∧ book (file [earlier 8] true) = none ∧
    book (file [earlier 8 101]) = none ∧
    book {individual with other := some {side true with own := some {limited.i with scope := .specified 8}}} = none ∧
    book {onEight with other := none} = none ∧
    book (file [earlier 9]) = none ∧
    book (file [later,earlier 7]) = none ∧
    book (file [earlier 7,⟨100,cash 8 4 51 ⟨2,0⟩⟩]) = none ∧
    invalid (cash 7 5 50) = none ∧ invalid (cash 7 5 5) = none ∧
    invalid (cash 7 5 51 ⟨1,1⟩) = none ∧ invalid (cash 7 5 51 now) = none ∧
    invalid (cash 7 5 51 ⟨2,2⟩) = none ∧ invalid (cash 7 5 51 ⟨0,2⟩) = none ∧
    invalid (cash 7 0) = none ∧ invalid {cash 7 5 with deal := 12} = none ∧
    invalid {cash 7 5 with what := {(cash 7 5).what with giver := 3}} = none ∧
    invalid {cash 7 5 with what := {(cash 7 5).what with recipient := 3}} = none ∧
    invalid {cash 7 5 with what := {(cash 7 5).what with object := .money 2}} = none := by
  repeat' first | apply And.intro | rfl

def seven : Book := [⟨100,cash 7 5,5⟩]
def eight : Book := [⟨100,cash 8 5,5⟩]
def z (u k : Nat) : Result := ⟨k,{loan 7 u with creditor := 2},limited.terms,now⟩
def duty (n : Nat) : Duty := {OriginalReceipt.Tests.mandate with amount := n}
def previous (ps : List Sheet) : Act :=
  ⟨7,⟨22,11,⟨1,3⟩,⟨1,2,100,51,ps⟩⟩⟩
def old := previous [leaf]
def again : Act := ⟨7,packet 1 [second]⟩
def stamp (t : Moment) (e : Act) : Act := {e with packet := {e.packet with time := t}}
def toPerson (n : Person) (e : Act) : Act :=
  {e with packet := {e.packet with what := {e.packet.what with recipient := n}}}
def forReceipt (k : Key) (e : Act) : Act :=
  {e with packet := {e.packet with what := {e.packet.what with receipt := k}}}

def query (x : Input) (es : List Act) (w := Repeat.retained) :=
  read x .quotation all ⟨es,.yes⟩ w
def snapshot (x : Input) (es : List Act) (w := Repeat.retained) :=
  (query x es w).map fun r => (r.report.duty,r.sheets,r.issued,r.report.papers)
def rest (x : Input) (es : List Act) (w := Repeat.retained) :=
  (query x es w).map fun r => r.report.papers
def required := [leaf,second]
def both := some (Status.remaining required)
def one := some (Status.remaining [second])
def after := asOf onSeven ⟨3,1⟩

theorem atReceipt :
    query onSeven [old] =
      some ⟨seven,⟨z 33 0,⟨100,excess.actual,33⟩,8,some (duty 33),.remaining [second]⟩,
        some required,some ⟨[leaf],[]⟩⟩ ∧
    query onEight [old] =
      some ⟨eight,⟨z 35 3,⟨100,excess.actual,35⟩,6,some (duty 35),.remaining required⟩,
        some required,some ⟨[],[]⟩⟩ ∧
    snapshot individual [] = some (some (duty 38),some required,some ⟨[],[]⟩,.remaining required) ∧
    snapshot onSeven [] = some (some (duty 33),some required,some ⟨[],[]⟩,.remaining required) ∧
    snapshot onSeven [old] .perReceipt =
      some (some (duty 33),some required,some ⟨[leaf],[]⟩,.remaining required) ∧
    snapshot onSeven [previous required] =
      some (some (duty 33),some required,some ⟨required,[]⟩,.remaining []) ∧
    snapshot after [old,again] =
      some (some (duty 33),some required,some ⟨[leaf],[second]⟩,.remaining []) ∧
    rest after [old,again] .perReceipt = some (.remaining [leaf]) ∧
    snapshot after [old,⟨7,box⟩] =
      some (some (duty 33),some required,some ⟨[leaf],required⟩,.remaining []) := by
  repeat' first | apply And.intro | rfl

theorem substitutions :
    rest onSeven [old] = one ∧ rest onSeven [{old with key := 8}] = both ∧
    rest onSeven [toPerson 3 old] = both ∧ rest onSeven [forReceipt 5 old] = both ∧
    rest onEight [old] = both ∧ rest onEight [{old with key := 8}] = both ∧
    rest onSeven [{old with packet := {old.packet with deal := 12}}] = both ∧
    rest onSeven [{old with packet := {old.packet with what := {old.packet.what with basis := 101}}}] = both ∧
    rest onSeven [{old with packet := {old.packet with what := {old.packet.what with giver := 0}}}] = both ∧
    rest onSeven [previous [leaf,leaf]] = one ∧
    rest onSeven [previous [leaf,{second with edition := 2}]] = one ∧
    rest onSeven [previous [leaf,{second with debt := loan 7 33}]] = one ∧
    rest onSeven [previous [leaf,{second with debt := loan 8 100}]] = one ∧
    rest onSeven [previous [leaf,{second with testifies := .receipt}]] = one ∧
    rest after [old,{again with key := 8}] = one ∧
    rest after [old,toPerson 3 again] = one ∧
    rest after [old,forReceipt 51 again] = one ∧
    rest after [old,⟨7,packet 1 [leaf]⟩] = one := by
  repeat' first | apply And.intro | rfl

theorem chronology :
    query (asOf onSeven ⟨2,0⟩) [old] = none ∧
    rest onSeven [stamp ⟨1,2⟩ old] = both ∧ rest onSeven [stamp ⟨1,1⟩ old] = both ∧
    rest onSeven [stamp now old] = both ∧ rest onSeven [stamp ⟨2,0⟩ old] = one ∧
    rest onSeven [old,stamp now again] = one ∧ rest onSeven [old,again] = one ∧
    rest after [old,stamp now again] = one ∧
    rest after [old,stamp ⟨2,2⟩ again] = some (.remaining []) ∧
    rest after [old,stamp ⟨3,2⟩ again] = one ∧
    rest after [stamp ⟨2,2⟩ old,again] = some (.remaining [leaf]) ∧
    rest after [again,old] = some .openFacts ∧
    rest onSeven [{old with packet := {old.packet with uid := 51}}] = some .openFacts ∧
    rest onSeven [{old with packet := {old.packet with uid := 50}}] = some .openFacts ∧
    rest onSeven [{old with packet := {old.packet with uid := 5}}] = some .openFacts := by
  repeat' first | apply And.intro | rfl

def inspect (v : Viewpoint) (f := all) (acts := Evidence.yes) (c := limited) :=
  (read {onSeven with c := c} v f ⟨[old],acts⟩ .retained).map fun r =>
    (r.report.title,r.report.duty,r.sheets,r.issued,r.report.papers)

def vary (xs : List Exceptions.Clause) (r := Exceptions.Reading.literal) :=
  inspect .quotation all .yes {limited with reading := r,rules := xs}

theorem incomplete :
    inspect .quotation {all with complete := .unknown} =
      some (z 33 0,some (duty 33),none,none,Status.openFacts) ∧
    inspect .quotation ⟨[{leaf with debt := loan 7 33}],.yes⟩ =
      some (z 33 0,some (duty 33),none,none,Status.openFacts) ∧
    inspect .quotation all .unknown =
      some (z 33 0,some (duty 33),some required,none,Status.openFacts) ∧
    inspect .exposition =
      some (z 33 0,some {duty 33 with reading := .exposition},some [leaf,second,more],
        some ⟨[leaf],[]⟩,.remaining [second,more]) ∧
    inspect .printed =
      some (z 33 0,some {duty 33 with reading := .printed},some [mine],
        some ⟨[],[]⟩,.remaining [mine]) := by
  repeat' first | apply And.intro | rfl

theorem exceptions :
    vary [pd .documents] = some (z 33 0,none,none,some ⟨[leaf],[]⟩,Status.changed) ∧
    vary [kp .documents] .interPartes = vary [pd .documents] ∧
    vary [kp .documents] .exposition = vary [pd .documents] ∧
    vary [pd .documents] .interPartes = inspect .quotation ∧
    vary [kp .documents] = inspect .quotation ∧
    vary [{pd .documents with effective := .unknown}] =
      some (z 33 0,none,none,some ⟨[leaf],[]⟩,Status.openFacts) ∧
    vary [pd .title] = none ∧ vary [pd .security] = inspect .quotation := by
  repeat' first | apply And.intro | rfl



def small := file [earlier 7] false 62 30
def former (x : Input) := OriginalReceipt.read x.c x.a .quotation all []

theorem comparison :
    (former onSeven).map (fun r => r.title.successor.units) = some 38 ∧
    (former onEight).map (fun r => r.title.successor.units) = some 38 ∧
    (former small).map (fun r => (r.title,r.duty,r.papers)) =
      some (z 30 8,some (duty 30),.remaining required) ∧
    (query small []).map (fun r => (r.report.title,r.report.duty,r.report.papers)) =
      some (z 30 3,some (duty 30),.remaining required) ∧
    (query small []).map Answer.report =
      (former small).map (fun r => {r with title := z 30 3}) :=
  ⟨rfl,rfl,rfl,rfl,noActs (x := small) (rs := seven) (z := z 30 3) (y := z 30 8)
    ((transfer_iff ..).mp rfl) rfl rfl _ _ _⟩

theorem existsHistory :
    Established onSeven seven (z 33 0) ∧ Established onEight eight (z 35 3) ∧
    Due onSeven .quotation (duty 33) ∧ Due onEight .quotation (duty 35) ∧
    Outstanding onSeven .quotation all ⟨[old],.yes⟩ .perReceipt (duty 33) leaf ∧
    ¬ Outstanding onSeven .quotation all ⟨[old],.yes⟩ .retained (duty 33) leaf := by
  have one := atReceipt.1
  have two := atReceipt.2.1
  have due := (due_iff onSeven .quotation all ⟨[old],.yes⟩ .retained (duty 33)).mp ⟨_,one,rfl⟩
  refine ⟨(transfer_iff ..).mp rfl,(transfer_iff ..).mp rfl,due,
    (due_iff _ _ _ _ _ _).mp ⟨_,two,rfl⟩,(difference ..).mpr ?_⟩
  exact ⟨due,(check_iff ..).mp rfl,⟨List.mem_cons_self ..,rfl⟩,(prior_iff ..).mp rfl,
    fun h => by have late := OriginalReceipt.strict _ _ _ _ h; contradiction⟩



theorem notFromJoint :
    ¬ ∃ f : Cover → Joint → Option Duty, ∀ x r, query x [] = some r →
      f x.c x.a = r.report.duty := by
  rintro ⟨f,h⟩
  have one : f onSeven.c onSeven.a = some (duty 33) :=
    h onSeven (answer onSeven .quotation all ⟨[],.yes⟩ .retained seven (z 33 0)) rfl
  have two : f onSeven.c onSeven.a = some (duty 35) :=
    h onEight (answer onEight .quotation all ⟨[],.yes⟩ .retained eight (z 35 3)) rfl
  have diff : (33 : Nat) = 35 := congrArg Duty.amount (Option.some.inj (one.symm.trans two))
  contradiction

def usedUp := file [⟨100,cash 8 40⟩]
theorem noCurrentDuty :
    History usedUp [⟨100,cash 8 40,40⟩] ∧
    (∀ d, ¬ Due usedUp .quotation d) ∧
    onSeven.a.actual = usedUp.a.actual ∧ (∃ d, Due onSeven .quotation d) := by
  refine ⟨(history_iff ..).mp rfl,?_,rfl,_,existsHistory.2.2.1⟩
  intro d h
  obtain ⟨r,t,_⟩ := (due_iff usedUp .quotation all ⟨[],.yes⟩ .retained d).mpr h
  have bad : query usedUp [] = none := rfl
  change query usedUp [] = some r at t
  rw [bad] at t
  contradiction



def modified := {onSeven with c := {limited with rules := [pd .documents]}}
theorem notFromTitle :
    ¬ ∃ f : Result → Option Duty, ∀ x r, query x [] = some r →
      f r.report.title = r.report.duty := by
  rintro ⟨f,h⟩
  have one : f (z 33 0) = some (duty 33) :=
    h onSeven (answer onSeven .quotation all ⟨[],.yes⟩ .retained seven (z 33 0)) rfl
  have two : f (z 33 0) = none :=
    h modified (answer modified .quotation all ⟨[],.yes⟩ .retained seven (z 33 0)) rfl
  rw [two] at one
  contradiction

theorem notFromDuty :
    ¬ ∃ f : Duty → Option (List Sheet), ∀ (b : File) r d,
      read onSeven .quotation b ⟨[],.yes⟩ .retained = some r →
      r.report.duty = some d → f d = r.sheets := by
  rintro ⟨f,h⟩
  let b : File := ⟨[leaf],.yes⟩
  have one : f (duty 33) = some required :=
    h all (answer onSeven .quotation all ⟨[],.yes⟩ .retained seven (z 33 0)) _ rfl rfl
  have two : f (duty 33) = some [leaf] :=
    h b (answer onSeven .quotation b ⟨[],.yes⟩ .retained seven (z 33 0)) _ rfl rfl
  have diff : (2 : Nat) = 1 := congrArg List.length (Option.some.inj (one.symm.trans two))
  contradiction

theorem notFromSheets :
    ¬ ∃ f : Duty → List Sheet → Status, ∀ es r d ps, query onSeven es = some r →
      r.report.duty = some d → r.sheets = some ps → f d ps = r.report.papers := by
  rintro ⟨f,h⟩
  have one : f (duty 33) required = .remaining [second] := h [old] _ _ _ atReceipt.1 rfl rfl
  have two : f (duty 33) required = .remaining required :=
    h [] (answer onSeven .quotation all ⟨[],.yes⟩ .retained seven (z 33 0)) _ _ rfl rfl rfl
  have diff : (1 : Nat) = 2 := congrArg List.length (Status.remaining.inj (one.symm.trans two))
  contradiction

end Dogma.Personal.DocumentPortion.Tests
