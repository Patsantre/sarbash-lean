import Dogma.CededRecordsTerm
import Dogma.AuthorityThenTests

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Dogma.Cession.CededRecords.Tests
open Cession.Trials (claim m)
open Obligations.IndependentGuarantee.Presentation (CopyForm)

def part (n : Nat) : Lot := ⟨claim 100,m,⟨3,6,true,true,n⟩,17⟩
def g : Grant := ⟨part 40,⟨some 2,some 3⟩,.atPrice (some 5),none,{}⟩
def limit : Moment := ⟨7,1⟩
def after : Moment := ⟨7,2⟩
def cut : Moment := ⟨8,0⟩
def first : Line :=
  ⟨⟨.document 31,3,⟨1,0⟩,1⟩,.common (claim 100),.certifiesRight,
   {key := 91,extra := some .copy,due := some limit},true,true⟩
def second : Line :=
  {ref := {first.ref with edition := 2},scope := .specific g.lot,role := .certifiesRight}
def info : Line :=
  {ref := {first.ref with material := .information 31},scope := .specific g.lot,role := .significant}
def sign (a : Line) (p : Person) : Signature := ⟨g.lot,a.ref,a.terms,p,⟨3,0⟩,true⟩
def both (a : Line) := [sign a 3,sign a 6]
def receive (a : Line) (k : Option CopyForm) (d := limit) : Arrival :=
  ⟨g.lot,a.ref,3,6,k,true,d,d⟩
def copy := receive first (some .copy)
def sheet := receive second (some .original)
def dataRow := receive info none
def base : File :=
  ⟨g,cut,cut,[first,second,info],true,both first,[],true,.fromPassage,{complete := .yes}⟩
def sent : File := {base with log := [copy,sheet,dataRow]}

def amounts (f : File) :=
  (run f).map fun y => (y.share.atDate,y.share.acquired.b.units,y.share.prior.b.units)
def checkList (f : File) :=
  ((run f).bind Report.forBuyer).map fun z => (z.rows.map Detail.status,z.complete)
def left (f : File) :=
  ((run f).bind Report.forBuyer).map fun z => z.unproved.map Line.ref

theorem passage :
    amounts base = some (⟨5,1⟩,40,60) ∧ amounts sent = amounts base ∧
    amounts {sent with cut := ⟨5,0⟩} = none ∧
    amounts {base with cut := m.date} = some (m.date,40,60) ∧
    amounts {sent with g := {g with byPact := .atPrice none}} = none ∧
    amounts {sent with g := {g with byLaw := some (.delayed 6)}} = none ∧
    amounts {base with g := {g with byPact := .byAct ⟨some 4,some 5⟩}} = amounts base ∧
    amounts {base with g := {g with basis := ⟨some 5,some 3⟩,byPact := .atAgreement}} =
      amounts base ∧
    amounts {base with g := {g with basis := ⟨none,some 3⟩}} = none ∧
    amounts {base with g := {g with lot := {g.lot with c := {g.lot.c with willTake := false}}}} = none ∧
    amounts {base with g := {g with lot := part 101}} = none ∧
    amounts {base with g := {g with facts := {cashPartBan := true}}} = none := by
  repeat' first | apply And.intro | rfl

def goods := {g with lot := {g.lot with r :=
  {g.lot.r with b := {g.lot.r.b with object := .thing 1}}}}

theorem divisibility :
    amounts {base with g := goods} = none ∧
    amounts {base with g := {goods with facts := {divisible := true}}} = amounts base ∧
    amounts {base with g := {goods with facts := {divisible := true,burden := true}}} = none ∧
    amounts {base with g := {goods with facts := {specialPart := some true}}} = amounts base := by
  repeat' first | apply And.intro | rfl

theorem inventory :
    checkList base = some ([.pending,.pending,.pending],.no) ∧
    checkList {base with log := [copy,copy]} = some ([.delivered,.pending,.pending],.no) ∧
    left {base with log := [copy]} = some [second.ref,info.ref] ∧
    left {base with log := [sheet]} = some [first.ref,info.ref] ∧
    left {base with log := [dataRow]} = some [first.ref,second.ref] ∧
    checkList sent = some ([.delivered,.delivered,.delivered],.yes) ∧
    checkList {sent with inventoryFull := false} = some ([.delivered,.delivered,.delivered],.unknown) ∧
    checkList {base with log := [copy],logFull := false} =
      some ([.delivered,.unverified,.unverified],.unknown) ∧
    checkList {sent with lines := [first,first]} = none ∧
    amounts {sent with lines := [first,first]} = amounts base ∧
    checkList {sent with seen := after} = none := by
  repeat' first | apply And.intro | rfl

def old := Mail.Trials.letter m 3 6 1
def new := Mail.Trials.letter m 6 6 1
def proof : Mail.Paper := ⟨m,2,3,.confirmation,true,⟨6,1⟩⟩
def ask (f : File) (ls : List (Lot × Mail.Letter)) (ps : List (Lot × Mail.Paper)) :=
  ((run {f with post := {letters := ls,papers := ps,complete := .yes}}).bind Report.forDebtor).map
    fun y => (y.course.current.b.units,y.mayWithhold,y.dateReached,y.onLetter.map (·.byAuthor))

theorem partialProof :
    ask sent [] [] = some (40,true,false,none) ∧
    ask base [] [(part 41,proof)] = some (40,true,false,none) ∧
    ask base [] [(part 40,proof)] = some (40,false,false,none) ∧
    ask sent [(part 40,new)] [({g.lot with revision := 18},proof)] =
      some (40,true,false,some .mayAsk) ∧
    ask base [(part 40,new)] [(part 40,proof)] = some (40,false,false,some .alreadyShown) ∧
    ask base [(part 40,new)] [(part 40,{proof with signer := 6})] =
      some (40,true,false,some .mayAsk) ∧
    ask base [(part 41,old)] [] = some (40,true,false,none) ∧
    ask base [(part 40,old)] [] = some (40,false,false,some .excluded) ∧
    left {base with post := {letters := [(part 40,old)],papers := [(part 40,proof)],complete := .yes}} =
      some [first.ref,second.ref,info.ref] := by
  repeat' first | apply And.intro | rfl

def status (f : File) (a := first) :=
  let d := detail f a
  (d.status,d.due,d.missed,d.concerns)

def altered := {first.terms with due := some after}
def one (x : Signature) := {sent with signs := [sign first 3,x]}

theorem assent :
    status sent = (.delivered,some limit,some .no,[]) ∧
    status {sent with signs := []} = (.pending,none,none,[]) ∧
    status (one (sign first 3)) = (.pending,none,none,[]) ∧
    status (one {sign first 6 with empowered := false}) = (.pending,none,none,[]) ∧
    status (one {sign first 6 with made := ⟨5,2⟩}) = (.pending,none,none,[]) ∧
    status (one {sign first 6 with lot := part 41}) = (.pending,none,none,[]) ∧
    status (one {sign first 6 with ref := second.ref}) = (.pending,none,none,[]) ∧
    status (one {sign first 6 with terms := altered}) = (.pending,none,none,[]) ∧
    status sent {first with permitted := false} = (.pending,none,none,[]) ∧
    status {sent with log := [receive first (some .original)],signs := []} =
      (.delivered,none,none,[]) ∧
    status {sent with log := [receive first (some .certifiedCopy)]} =
      (.pending,some limit,some .yes,[.furtherPact 91]) ∧
    status {sent with log := [receive second (some .copy)]} second =
      (.pending,none,none,[]) := by
  repeat' first | apply And.intro | rfl

def extra := {info with
  role := Role.other, terms := {key := 77, add := true, due := some limit}
  permitted := true, condition390 := true}
def more := {base with lines := [first,extra],signs := both extra}

theorem source :
    status {base with signs := []} info = (.pending,none,none,[]) ∧
    status {base with signs := []} extra = (.outside,none,none,[]) ∧
    status more extra = (.pending,some limit,some .yes,[]) ∧
    status {more with log := [dataRow]} extra = (.delivered,some limit,some .no,[]) ∧
    checkList {base with log := [copy],lines := [first,
      {second with scope := .specific (part 41)},{info with role := .certifiesRight}]} =
      some ([.delivered,.outside,.outside],.yes) ∧
    status sent {first with role := .other} = (.outside,none,none,[]) ∧
    status sent {first with scope := .common (claim 99)} = (.outside,none,none,[]) ∧
    left {sent with log := [sheet,copy,{dataRow with recipient := 2}]} = some [info.ref] ∧
    left {sent with log := [sheet,copy,{dataRow with covers := false}]} = some [info.ref] := by
  repeat' first | apply And.intro | rfl


def moveLimit (d : Moment) :=
  let a := {first with terms := {first.terms with due := some d}}
  {base with lines := [a],signs := both a,log := [copy]}

def inspectLimit (f : File) :=
  ((run f).bind Report.forBuyer).map fun z =>
    z.rows.map (fun q => (q.status,q.due,q.timely,q.missed,q.concerns))

theorem pactTime :
    amounts (moveLimit after) = amounts (moveLimit ⟨7,0⟩) ∧
    inspectLimit (moveLimit ⟨7,0⟩) =
      some [(.delivered,some ⟨7,0⟩,some false,some .yes,[.furtherPact 91])] ∧
    inspectLimit (moveLimit limit) = some [(.delivered,some limit,some true,some .no,[])] ∧
    inspectLimit (moveLimit ⟨4,0⟩) =
      some [(.delivered,some ⟨4,0⟩,some false,some .conflict,[])] ∧
    inspectLimit {moveLimit limit with signs := []} = some [(.pending,none,none,none,[])] := by
  repeat' first | apply And.intro | rfl

def withOne (x : Arrival) := {base with log := [x]}
def tardy := receive first (some .copy) after
def advance := receive first (some .original) ⟨4,1⟩
def breach := (Fate.pending,some limit,some Evidence.yes,[Warranty.Concern.furtherPact 91])

theorem time :
    status {base with cut := ⟨7,0⟩} = (.pending,some limit,some .unknown,[]) ∧
    status {base with cut := limit} = (.pending,some limit,some .unknown,[]) ∧
    status {sent with cut := limit} = (.delivered,some limit,some .unknown,[]) ∧
    (detail {sent with cut := limit} first).timely = some true ∧
    status {base with cut := after} = breach ∧
    status {sent with cut := after} = (.delivered,some limit,some .no,[]) ∧
    status (withOne tardy) = (.delivered,some limit,some .yes,[.furtherPact 91]) ∧
    checkList {sent with log := [tardy,sheet,dataRow]} =
      some ([.delivered,.delivered,.delivered],.yes) ∧
    status {base with log := [tardy,copy]} = (.delivered,some limit,some .no,[]) ∧
    status {base with logFull := false} = (.unverified,some limit,some .unknown,[]) ∧
    status base {first with condition390 := false} = (.pending,some limit,some .yes,[]) ∧
    status (withOne {copy with known := ⟨9,0⟩}) = (.unverified,some limit,some .unknown,[]) ∧
    status {withOne {copy with known := ⟨9,0⟩} with seen := ⟨9,0⟩} =
      (.delivered,some limit,some .no,[]) ∧
    status (withOne {copy with known := ⟨7,0⟩}) = (.unverified,some limit,some .unknown,[]) ∧
    status (withOne {copy with received := ⟨0,0⟩}) = (.unverified,some limit,some .unknown,[]) ∧
    status (withOne advance) = breach ∧
    status {withOne advance with timing := .sameDeal} = (.delivered,some limit,some .no,[]) := by
  repeat' first | apply And.intro | rfl



def r := asTerm base first 31 limit
def erased := Warranty.Additional.noticed r cut cut [project r sheet] true

theorem collision :
    sheet.ref.material = first.ref.material ∧ sheet.ref.edition ≠ first.ref.edition ∧
    sheet.row.delivers m 3 (need base first) cut = true ∧ counts base first sheet = false ∧
    erased = .no ∧ status (withOne sheet) = breach ∧
    status (withOne {sheet with ref := first.ref}) = (.delivered,some limit,some .no,[]) ∧
    status (withOne {copy with ref := {first.ref with issuer := 2}}) = breach ∧
    status (withOne {copy with ref := {first.ref with dated := ⟨1,1⟩}}) = breach ∧
    status (withOne {copy with lot := part 41}) = breach ∧
    status (withOne {copy with lot := {g.lot with revision := 18}}) = breach ∧
    status (withOne {copy with sender := 2}) = breach ∧
    status (withOne {copy with recipient := 2}) = breach ∧
    status (withOne {copy with covers := false}) = breach := by
  repeat' first | apply And.intro | rfl | decide



theorem flatList :
    Materials.pending .textual m .transaction cut [need sent first,need sent second]
      [copy.row,sheet.row] = none ∧
    legacy (withOne sheet) first = some [need base first] ∧
    legacy (withOne sheet) second = some [] ∧
    legacy sent first = some [] ∧ legacy sent second = some [] ∧
    left sent = some [] := by
  repeat' first | apply And.intro | rfl

theorem statutoryBoundary :
    Materials.provider .textual m (.statutory none) = none ∧
    Materials.provider .byPurpose m (.statutory none) = some 3 ∧
    Materials.provider .textual m (.statutory (some 9)) = some 9 := by
  exact ⟨rfl,rfl,rfl⟩

namespace Sale
open AuthorityThen.Tests (ledger d1 target empty)
def whole := {base with g := {g with lot := saleLot target},seen := ⟨8,1⟩}
def test (f : File) (a : AuthorityThen.Sale) :=
  (posted f (ledger d1) a).map fun y =>
    (y.1.share.acquired.b.units,y.1.share.prior.b.units,y.1.forBuyer.map Inventory.complete)

theorem authority :
    test whole target = some (100,0,some .no) ∧
    test base target = none ∧ test whole empty = none ∧
    test {whole with g := {whole.g with byLaw := some (.delayed 7)}} target = none ∧
    test {whole with g := {whole.g with lot := {whole.lot with revision := 18}}} target = none := by
  repeat' first | apply And.intro | rfl
end Sale

end Dogma.Cession.CededRecords.Tests
