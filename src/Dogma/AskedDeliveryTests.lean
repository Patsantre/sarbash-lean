import Dogma.AskedDeliveryLiability

set_option autoImplicit false
namespace Dogma.AskedDelivery.Tests
open Redress.Actors (Destination)

def due : Moment := ⟨8,9⟩
def nextDay : Moment := ⟨9,1⟩
def debt := (Actor.forDebtor (.thing 61) 30 8 100).principal
def order := Actor.instruction true false
def mandate : Mandate := ⟨debt,due,order⟩

def lot (obj n : Nat) : Item Delivery :=
  ⟨8,17,due,⟨7,30,20,.thing obj,n⟩⟩

def history (rows : List (Item Delivery)) : History :=
  ⟨debt,due,mandate,rows,⟨10,1⟩,true,[]⟩

def ordinary : Statute := ⟨.no,.no,.no,.no⟩
def link : Defects.Link := ⟨6,7,30,due,.yes⟩


def record (xs : List (Item Delivery)) : File :=
  ⟨mandate,xs,link,ordinary,.no⟩

def part := lot 61 99
def full := lot 61 100
def alien := lot 62 100
def short := history [part]
def wrong := history [alien]
def one := record [part]
def other := record [alien]

def showCase (h : History) (a : File) (v := Defects.Reading.context) :=
  (evaluate h a v).map fun r =>
    (r.figures.kind, r.figures.initial.openAmount, r.figures.current.openAmount, r.liable)

theorem delivery :
    showCase short one = some (.short,1,1,.party 10) ∧
    showCase (history [full]) (record [full]) = some (.covered,0,0,.absent) ∧
    showCase wrong other = some (.wrong,100,100,.party 10) ∧
    showCase (history []) (record []) = some (.missing,100,100,.party 10) ∧
    showCase (history [lot 61 0]) (record []) = some (.missing,100,100,.party 10) ∧
    calculate (history [lot 61 101]) = some ⟨⟨100,0,1⟩,⟨100,0,1⟩,false⟩ := by
  repeat' first | apply And.intro | rfl

def early := {part with time := ⟨8,8⟩}
def endPiece : Item Delivery := {lot 61 1 with uid := 9}
def latePiece := {endPiece with time := nextDay}
def lateAlien := {latePiece with what := {latePiece.what with object := .thing 62}}
def mixed := {endPiece with what := {endPiece.what with object := .thing 62}}
def filled := history [part,latePiece]


theorem completion :
    showCase filled one = some (.short,1,0,.party 10) ∧
    showCase (history [part,lateAlien]) one = some (.short,1,1,.party 10) ∧
    showCase (history [early,latePiece]) (record [early]) = some (.short,1,0,.party 10) ∧
    showCase (history [early,endPiece]) (record [early,endPiece]) = some (.covered,0,0,.absent) ∧
    showCase (history [early,mixed]) (record [early,mixed]) = some (.mixed,1,1,.party 10) ∧
    showCase {filled with asOf := ⟨8,10⟩} one = some (.short,1,1,.party 10) ∧
    showCase (history [{full with time := ⟨8,10⟩}]) (record []) =
      some (.missing,100,0,.party 10) ∧
    calculate {short with asOf := due} = none := by
  repeat' first | apply And.intro | rfl

def shortageLaw := {ordinary with short := .yes}
def substitutionLaw := {ordinary with wrong := .yes}
def broader := {other with within313 := .yes}

theorem exceptions :
    showCase short {one with special := shortageLaw} = some (.short,1,1,.party 30) ∧
    showCase short {one with special := substitutionLaw} = some (.short,1,1,.party 10) ∧
    showCase wrong {other with special := shortageLaw} = some (.wrong,100,100,.party 10) ∧
    showCase wrong {other with special := substitutionLaw} = some (.wrong,100,100,.party 30) ∧
    showCase wrong broader .context = some (.wrong,100,100,.party 10) ∧
    showCase wrong broader .literal = some (.wrong,100,100,.party 30) ∧
    showCase wrong other .literal = some (.wrong,100,100,.party 10) ∧
    showCase short {one with within313 := .yes} .literal = some (.short,1,1,.party 30) ∧
    showCase (history []) {record [] with within313 := .yes} .literal =
      some (.missing,100,100,.party 10) ∧
    showCase (history []) {record [] with special := {ordinary with missing := .yes}} =
      some (.missing,100,100,.party 30) ∧
    showCase (history [full]) {record [full] with within313 := .yes, special := shortageLaw}
      .literal = some (.covered,0,0,.absent) := by
  repeat' first | apply And.intro | rfl

def cause (c : Evidence) := {one with link := {link with caused := c}}
def statute (c : Evidence) := {one with special := {ordinary with short := c}}

theorem evidence :
    showCase short (cause .unknown) = some (.short,1,1,.needFact) ∧
    showCase short (cause .no) = some (.short,1,1,.absent) ∧
    showCase short (cause .conflict) = some (.short,1,1,.conflict) ∧
    showCase short {(cause .no) with special := shortageLaw} = some (.short,1,1,.absent) ∧
    showCase short (statute .unknown) = some (.short,1,1,.needLaw) ∧
    showCase short (statute .conflict) = some (.short,1,1,.conflict) ∧
    showCase short {one with within313 := .unknown} .literal = some (.short,1,1,.needFact) ∧
    showCase short {one with within313 := .conflict} .literal = some (.short,1,1,.conflict) ∧
    showCase short {statute .unknown with within313 := .yes} .literal =
      some (.short,1,1,.party 30) ∧
    showCase short {statute .conflict with within313 := .yes} .literal =
      some (.short,1,1,.conflict) := by
  repeat' first | apply And.intro | rfl

def newDebtor := Cession.replace debt .debtor 11
def newCreditor := Cession.replace debt .creditor 21
def newGoods := {debt with object := .thing 62}
def newOrder := {order with what := {order.what with performer := 31}}
def otherHand := {part with what := {part.what with giver := 31}}
def otherSide := {part with what := {part.what with recipient := 21}}
def changed (b : Bond) (o : Item Actor.Order) (e : Item Delivery) : History :=
  {short with debt := b, asked := ⟨b,due,o⟩, rows := [e]}
def debtor11 := changed newDebtor {order with what := {order.what with giver := 11}} part
def creditor21 := changed newCreditor {order with what := {order.what with toWhom := 21}} otherSide
def agent31 := changed debt newOrder otherHand
def goods62 := changed newGoods order part



theorem substitutions :
    calculate {short with debt := newDebtor} = none ∧
    calculate {short with debt := newCreditor} = none ∧
    calculate {short with debt := newGoods} = none ∧
    calculate {short with debt := {debt with units := 99}} = none ∧
    calculate {short with due := ⟨8,10⟩} = none ∧
    showCase debtor11 one = some (.short,1,1,.needFact) ∧
    showCase debtor11 {one with mandate := debtor11.asked} = some (.short,1,1,.party 11) ∧
    showCase creditor21 one = some (.short,1,1,.needFact) ∧
    showCase creditor21 {record [otherSide] with mandate := creditor21.asked} =
      some (.short,1,1,.party 10) ∧
    showCase agent31 (statute .yes) = some (.short,1,1,.needFact) ∧
    showCase agent31 ⟨agent31.asked,[otherHand],{link with performer := 31},shortageLaw,.no⟩ =
      some (.short,1,1,.party 31) ∧
    showCase goods62 one = some (.wrong,100,100,.needFact) ∧
    showCase goods62 {one with mandate := goods62.asked} = some (.wrong,100,100,.party 10) ∧
    showCase (changed newGoods order alien) other = some (.covered,0,0,.absent) := by
  repeat' first | apply And.intro | rfl

def directed (o : Item Actor.Order) := {short with asked := {mandate with order := o}}
def accepted := directed (Actor.instruction false true)
def remoteStaff := {Actor.staff with untilTime := some due}
def self := {debt with creditor := 10}

theorem gates :
    calculate {short with complete := false} = none ∧
    calculate {short with jobs := [Actor.staff]} = none ∧
    calculate {history [early] with jobs := [remoteStaff]} = none ∧
    calculate (history [part,part]) = none ∧
    calculate (history [part,endPiece]) = none ∧
    calculate (history [latePiece,part]) = none ∧
    calculate (history [{part with uid := 6}]) = none ∧
    calculate (history [otherHand]) = none ∧
    calculate (directed {order with time := due}) = none ∧
    calculate (directed {order with time := nextDay}) = none ∧
    calculate (directed (Actor.instruction false false)) = none ∧
    calculate (changed self {order with what := {order.what with toWhom := 10}}
      {part with what := {part.what with recipient := 10}}) = none ∧
    showCase accepted {one with mandate := accepted.asked} = some (.short,1,1,.party 10) := by
  repeat' first | apply And.intro | rfl

theorem different_records :
    showCase (history [otherSide]) one = some (.missing,100,100,.needFact) ∧
    showCase (history [{part with deal := 18}]) one = some (.missing,100,100,.needFact) ∧
    showCase (history [{part with what := {part.what with forKey := 70}}]) one =
      some (.missing,100,100,.needFact) ∧
    showCase (history [{part with uid := 18}]) one = some (.short,1,1,.needFact) ∧
    showCase (history [lot 63 100]) {other with special := substitutionLaw} =
      some (.wrong,100,100,.needFact) ∧
    showCase short {one with link := {link with occasion := nextDay}} = some (.short,1,1,.needFact) ∧
    showCase short {one with link := {link with order := 9}} = some (.short,1,1,.needFact) ∧
    showCase short {one with link := {link with debt := 8}} = some (.short,1,1,.needFact) ∧
    showCase short {one with link := {link with performer := 31}} = some (.short,1,1,.needFact) := by
  repeat' first | apply And.intro | rfl



theorem counterexamples :
    (∃ h f, calculate h = some f ∧ f.current.openAmount = 0 ∧
      f.kind = .short ∧ 0 < f.initial.openAmount) ∧
    (∃ h f, calculate h = some f ∧ f.initial.credited = 0 ∧
      f.kind = .wrong ∧ ∃ e, Arrived h h.due e) := by
  refine ⟨⟨filled,measure filled,rfl,rfl,rfl,by decide⟩,
    ⟨wrong,measure wrong,rfl,rfl,rfl,alien,(receipts_iff ..).mp ?_⟩⟩
  exact List.mem_cons_self ..

end Dogma.AskedDelivery.Tests
