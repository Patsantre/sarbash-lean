import Dogma.ReturnAnchorDecision

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace Dogma.ReturnAnchor.Tests
open One.History Backing Backing.Return




def transfer : Bond := ⟨7,17,40,.agreement,20,10,.doAct,.right 9,3⟩
def price : Bond := ⟨8,17,40,.agreement,10,20,.doAct,.money 1,4⟩
def grant : Item Delivery := ⟨51,17,⟨1,1⟩,7,20,10,.right 9,3⟩
def cash : Item Delivery := ⟨52,17,⟨1,2⟩,8,10,20,.money 1,4⟩
def back (n : Nat) : Item Delivery := ⟨53,17,⟨1,3⟩,51,10,20,.right 9,n⟩
def mixed (x : Item Delivery) : ReturnLog.Ledger :=
  ⟨transfer,price,.invalidated,some true,⟨1,2⟩,
    [⟨grant,.original⟩,⟨cash,.original⟩,⟨x,.repayment⟩],⟨1,4⟩⟩
def undo : Bond := ⟨51,17,51,.restitution,10,20,.doAct,.right 9,3⟩
def refund : Bond := ⟨52,17,52,.restitution,20,10,.doAct,.money 1,4⟩
def input (l : ReturnLog.Ledger) : File := ⟨l,9,1,fun _ => some 40⟩
def partialFile := input (mixed (back 2))
def early := input { partialFile.book with cut := ⟨1,2⟩ }

def clause (b : Bond) : Relation := ⟨b,.pledge,31,b.creditor,b.key,b.deal⟩


def deed (bs : List Bond) : Pledge :=
  ⟨70,.thing 77,31,true,bs.map clause,.upTo (.right 9) 2⟩
def forPrice := deed [price]
def forTransfer := deed [transfer]
def whole := deed [transfer,price]
def row (a : Account) (z : Finding) : Result := ⟨undo,a,40,70,.thing 77,31,z⟩
def report (v : Rule) (f : File) (p : Pledge) := evaluate v f p (some true)
def afterTwo := row ⟨2,1,0⟩
def before := row ⟨0,3,0⟩

theorem b979 :
    ReturnLog.Admissible partialFile.book ∧
    RestoredAll.initial (ReturnLog.file partialFile.book) = some [undo,refund] ∧
    ReturnLog.statement partialFile.book = some [(undo,⟨2,1,0⟩),(refund,⟨0,4,0⟩)] ∧
    entries early = some [(undo,⟨0,3,0⟩)] ∧
    Owed partialFile undo ⟨2,1,0⟩ ∧
    entries (input {partialFile.book with rows := [⟨cash,.original⟩]}) = some [] ∧
    entries (input {partialFile.book with rows := [⟨grant,.original⟩]}) =
      some [(undo,⟨0,3,0⟩)] := by
  exact ⟨(ReturnLog.safe_iff _).mp rfl,rfl,rfl,rfl,
    (owed_iff ..).mp ⟨_,rfl,List.mem_cons_self ..⟩,rfl,rfl⟩



theorem changedQuantity :
    ReturnLog.statement (mixed (back 1)) = some [(undo,⟨1,2,0⟩),(refund,⟨0,4,0⟩)] ∧
    report .risk (input (mixed (back 1))) forPrice =
      some [row ⟨1,2,0⟩ (.covered 2)] ∧
    report .risk partialFile forPrice = some [afterTwo (.covered 1)] ∧
    report .risk (input (mixed (back 3))) forPrice = some [row ⟨3,0,0⟩ .discharged] ∧
    report .risk (input (mixed (back 4))) forPrice = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem b984Matrix :
    (linked .risk partialFile forPrice,linked .performance partialFile forPrice) =
      (true,false) ∧
    (linked .risk partialFile forTransfer,linked .performance partialFile forTransfer) =
      (false,true) ∧
    (linked .risk partialFile whole,linked .performance partialFile whole) =
      (true,true) ∧
    report .risk partialFile forPrice = some [afterTwo (.covered 1)] ∧
    report .performance partialFile forPrice = some [afterTwo .unlinked] ∧
    report .risk partialFile forTransfer = some [afterTwo .unlinked] ∧
    report .performance partialFile forTransfer = some [afterTwo .needsTitle] ∧
    report .risk partialFile whole = some [afterTwo (.covered 1)] ∧
    report .performance partialFile whole = some [afterTwo (.covered 1)] ∧
    report .joint partialFile forTransfer = some [afterTwo .unlinked] ∧
    report .joint partialFile forPrice = some [afterTwo .unlinked] ∧
    report .joint partialFile whole = some [afterTwo (.covered 1)] := by
  repeat' first | apply And.intro | rfl

theorem b983 :
    report .risk early forPrice = some [before (.covered 2)] ∧
    report .lapse early forPrice = some [before .unlinked] ∧
    report .performance early whole = some [before (.covered 2)] ∧
    report .lapse partialFile whole = some [afterTwo .unlinked] ∧
    report .risk partialFile {whole with effective := false} = some [afterTwo .unlinked] ∧
    report .risk partialFile {whole with limit := .upTo (.right 9) 0} =
      some [afterTwo .unlinked] ∧
    evaluate .risk partialFile whole none = some [afterTwo .propertyOpen] ∧
    evaluate .risk partialFile whole (some false) = some [afterTwo .outsideProperty] ∧
    report .risk (input {partialFile.book with status := .contested}) whole = none ∧
    report .risk (input {partialFile.book with inKind := none}) whole = none ∧
    report .risk (input {partialFile.book with inKind := some false}) whole = none := by
  repeat' first | apply And.intro | rfl

theorem noPrice :
    report .risk partialFile {forPrice with limit := .upTo (.money 1) 2} =
      some [afterTwo .unmeasured] ∧
    report .performance partialFile {whole with limit := .upTo (.right 8) 2} =
      some [afterTwo .unmeasured] ∧
    report .joint partialFile {whole with limit := .unspecified} =
      some [afterTwo .unmeasured] ∧
    report .risk early {forPrice with limit := .unlimited} = some [before (.covered 3)] ∧
    report .risk partialFile {whole with asset := .thing 78} =
      some [⟨undo,⟨2,1,0⟩,40,70,.thing 78,31,.covered 1⟩] := by
  repeat' first | apply And.intro | rfl

def elsewhere := deed [{transfer with source := 99},{price with source := 99}]
def anotherFile : File :=
  ⟨{ partialFile.book with
       first := {transfer with source := 99}
       second := {price with source := 99} },9,1,fun _ => some 99⟩

theorem sameDealOtherSource :
    report .risk partialFile (deed [{price with source := 99}]) =
      some [afterTwo .unlinked] ∧
    report .performance partialFile elsewhere = some [afterTwo .unlinked] ∧
    report .joint partialFile elsewhere = some [afterTwo .unlinked] ∧
    entries anotherFile = entries partialFile ∧
    report .risk anotherFile whole = some [{afterTwo .unlinked with agreement := 99}] ∧
    report .joint anotherFile elsewhere = some [{afterTwo (.covered 1) with agreement := 99}] ∧
    entries (input {partialFile.book with second := {price with source := 99}}) = none ∧
    report .risk {partialFile with document := fun k => if k = 53 then some 99 else some 40}
      whole = some [before (.covered 2)] ∧
    entries {partialFile with document := fun k => if k = 53 then none else some 40} = none ∧
    entries {partialFile with document := fun _ => some 99} = some [] := by
  repeat' first | apply And.intro | rfl

def tamper (d : Delivery) := input (mixed {back 2 with what := d})
theorem tryToBreak :
    entries (tamper {(back 2).what with forKey := 7}) = none ∧
    entries (tamper {(back 2).what with forKey := 52}) = none ∧
    entries (tamper {(back 2).what with object := .right 8}) = none ∧
    entries (tamper {(back 2).what with giver := 31}) = none ∧
    entries (input (mixed {back 2 with uid := 51})) = none ∧
    entries (input (mixed {back 2 with time := ⟨1,1⟩})) = none ∧
    entries (input (mixed {back 2 with deal := 18})) = entries early ∧
    report .risk partialFile (deed [{price with basis := .injury}]) =
      some [afterTwo .unlinked] ∧
    report .risk partialFile {forPrice with provider := 32} =
      some [⟨undo,⟨2,1,0⟩,40,70,.thing 77,32,.unlinked⟩] ∧
    report .risk partialFile {forPrice with terms := [{clause price with beneficiary := 10}]} =
      some [afterTwo .unlinked] ∧
    report .risk partialFile {forPrice with terms := [{clause price with link := 7}]} =
      some [afterTwo .unlinked] ∧
    report .joint partialFile (deed [transfer,transfer,price,price]) =
      some [afterTwo (.covered 1)] := by
  repeat' first | apply And.intro | rfl

def ask := answer .risk partialFile whole (some true)
theorem addressed :
    ask 40 70 (.thing 77) undo = some [afterTwo (.covered 1)] ∧
    ask 99 70 (.thing 77) undo = some [] ∧
    ask 40 71 (.thing 77) undo = some [] ∧
    ask 40 70 (.thing 78) undo = some [] ∧
    ask 40 70 (.right 9) undo = some [] ∧
    ask 40 70 (.thing 77) {undo with basis := .injury} = some [] ∧
    ask 40 70 (.thing 77) {undo with source := 7} = some [] ∧
    ask 40 70 (.thing 77) {undo with object := .money 1} = some [] ∧
    ask 40 70 (.thing 77) price = some [] ∧
    ask 40 70 (.thing 77) refund = some [] := by
  repeat' first | apply And.intro | rfl




def old (b : Bond) (xs : List (Item Delivery)) : AssetReturn.Request :=
  ⟨⟨b,xs⟩,⟨1,4⟩,⟨1,5⟩,some true,some true,some true,
   ⟨b,⟨b.key,.pledge,true,some 2,false,false⟩⟩⟩
def oldView (r : AssetReturn.Request) :=
  (AssetReturn.read .relative r).map fun ys => ys.map fun (_,d,z) => (d.balance,z)
def unpaid := input {partialFile.book with rows := [⟨grant,.original⟩]}
def asPrice := {issue transfer with object := .money 1}
theorem compared :
    oldView (old asPrice [grant]) = some [(0,.absent)] ∧
    oldView (old (issue transfer) [grant,cash,back 2]) =
      some [(3,.accessory .restitution 2)] ∧
    oldView (old (issue transfer) [grant,cash,⟨53,17,⟨1,3⟩,7,10,20,.right 9,2⟩]) =
      some [(1,.accessory .restitution 1)] ∧
    report .risk unpaid forPrice = some [before (.covered 2)] ∧
    report .performance unpaid forPrice = some [before .unlinked] ∧
    report .performance unpaid forTransfer = some [before .needsTitle] ∧
    report .joint unpaid whole = some [before (.covered 2)] ∧
    report .risk partialFile whole = some [afterTwo (.covered 1)] := by
  repeat' first | apply And.intro | rfl




def splitGrant := input {partialFile.book with rows :=
  [⟨{grant with what := {grant.what with units := 1}},.original⟩,
   ⟨⟨54,17,⟨1,2⟩,7,20,10,.right 9,2⟩,.original⟩]}
theorem collision :
    report .risk partialFile (deed [{price with key := 22}]) = some [afterTwo .unlinked] ∧
    report .performance partialFile (deed [{transfer with key := 21}]) =
      some [afterTwo .unlinked] ∧
    report .risk partialFile (deed [{price with object := .right 9}]) =
      some [afterTwo .unlinked] ∧
    ReturnLog.statement splitGrant.book =
      some [({undo with units := 1},⟨0,1,0⟩),
        (⟨54,17,54,.restitution,10,20,.doAct,.right 9,2⟩,⟨0,2,0⟩)] ∧
    report .risk splitGrant whole = none := by
  repeat' first | apply And.intro | rfl

end Dogma.ReturnAnchor.Tests
