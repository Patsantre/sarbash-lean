import Dogma.CessionBalanceLedger
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4100000
namespace Dogma.Cession.Bank.Remainder.Tests
open Mail



def original : Right :=
  ⟨⟨41,61,71,.agreement,11,21,.doAct,.money 9,73⟩,.ordinary,⟨⟨5,0⟩,none,none⟩⟩
def nextRight : Move := ⟨101,61,41,11,21,31,⟨3,1⟩⟩
def creditAt := Moment.mk 5 2
def sample : File := {
  rights:=⟨original,nextRight,⟨21,31,true,true,73⟩,{},9,true,210,310⟩
  order:=⟨103,nextRight,11,310,19,⟨5,1⟩⟩
  payment:=⟨104,103,nextRight,11,9,310,19,creditAt,true⟩
  now:=creditAt
  charge:=⟨104,nextRight,11,9,0,0,false,false⟩
  costView:=.paragraph
  box:=⟨.writing,[],[]⟩
  complete:=.yes }

def view (f : File) (k := Aim.specified) :=
  (showAt f k).map fun z =>
    (z.assigned,z.received,z.originalField,z.atBooking,z.asOfNow)
def may : Defence := .decided true none
def proved : Defence := .decided false none
def request : Defence := .decided true (some .mayAsk)
def excepted : Defence := .decided false (some .excluded)
def advised (p : Person) (t := Moment.mk 4 3) : Letter :=
  ⟨nextRight,p,11,31,true,true,nextRight.date,some t⟩
def doc : Paper := ⟨nextRight,11,31,.contract,true,⟨7,2⟩⟩
def note := {doc with signer:=21,offered:=.confirmation}
def file (ls : List Letter := []) (ds : List Paper := []) (t := creditAt) :=
  {sample with box:=⟨.writing,ls,ds⟩,now:=t}

theorem compared :
    view sample=some (54,31,false,may,may) ∧
    view sample (.general 0 19)=some (54,31,false,may,may) ∧
    view sample (.general 1 18)=none ∧
    view (file [advised 31])=some (54,31,true,request,request) ∧
    view (file [advised 21])=some (54,31,false,excepted,excepted) ∧
    view (file [advised 21]) (.general 0 19)=some (54,31,false,excepted,excepted) := by
  repeat' first | apply And.intro | rfl

theorem later :
    view (file [] [doc] ⟨7,1⟩)=some (54,31,false,may,may) ∧
    view (file [] [doc] ⟨7,2⟩)=some (54,31,false,may,proved) ∧
    view (file [] [note] ⟨7,2⟩) (.general 0 19)=some (54,31,false,may,proved) ∧
    view (file [] [{note with signer:=31}] ⟨7,2⟩)=some (54,31,false,may,may) ∧
    view (file [advised 31] [doc] ⟨7,2⟩)=
      some (54,31,true,request,.decided false (some .alreadyShown)) ∧
    view (file [advised 21 ⟨5,3⟩] [] ⟨5,3⟩)=some (54,31,false,may,excepted) := by
  repeat' first | apply And.intro | rfl

def done := {sample with
  order:={sample.order with amount:=73}
  payment:={sample.payment with amount:=73}}

theorem checks :
    view done=some (0,31,false,.settled,.settled) ∧
    view {sample with complete:=.unknown}=some (54,31,false,.incomplete,.incomplete) ∧
    view (file [{advised 21 ⟨5,3⟩ with sent:=⟨5,4⟩}] [] ⟨5,3⟩)=
      some (54,31,false,may,.badDate) ∧
    view {sample with payment:={sample.payment with received:=false}}=none ∧
    view {sample with payment:={sample.payment with unit:=8}}=none ∧
    view {sample with payment:={sample.payment with fromParty:=31}}=none ∧
    view {sample with payment:={sample.payment with id:=103}}=none ∧
    view {sample with now:=⟨5,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def splitFile := {sample with
  rights:={sample.rights with bargain:={sample.rights.bargain with quantity:=12}}
  payment:={sample.payment with number:=210}}

theorem choices :
    view splitFile=none ∧
    view splitFile (.general 19 0)=some (12,21,false,may,may) ∧
    view splitFile (.general 8 11)=some (1,21,false,may,may) ∧
    view splitFile (.general 7 12)=some (0,21,false,.settled,.settled) ∧
    view splitFile (.general 6 13)=none ∧
    view splitFile (.general 7 11)=none ∧
    (showAt splitFile (.general 7 12)).map (fun z => (z.intended,z.received,z.retained))=
      some (some 31,21,54) := by
  repeat' first | apply And.intro | rfl

theorem oneBook :
    ∃ e y, credit sample.rights sample.order sample.payment sample.now=some e ∧
      WithoutLetter.inspect (journal sample e)=some y ∧ y.move=nextRight ∧
      y.course.current.b.units=54 ∧ y.mayWithhold=true ∧ y.onLetter.map (·.byAuthor)=none ∧
      y.course.toHolder+y.course.toOthers=19 ∧ y.course.ineffective=0 := by
  let z : Position := ⟨11,some 31,31,0,54,0,19,0,false,may,may⟩
  exact linked sample z true none rfl rfl rfl

end Dogma.Cession.Bank.Remainder.Tests
