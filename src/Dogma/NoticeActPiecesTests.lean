import Dogma.NoticeActPieces
import Dogma.NoticeContributionTests


set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
namespace Dogma.Repeat.NoticeService.ByAct.Pieces.Examples
open NoticeService.Tests (t empty box quote author)
open NoticeThing (Transfer Mail)
open InRight.Trial (signal)

def actFile (o : Object) (n paid : Nat) : Transfer :=
  let b : Bond := ⟨7,51,31,.agreement,10,20,.doAct,o,n⟩
  let a : Item Delivery := ⟨61,51,t 10,⟨7,10,20,o,paid⟩⟩
  let k : Item Accepted.Decision := ⟨62,51,t 12,⟨20,7,61,.yes⟩⟩
  let p : Personal.Instrument :=
    {id:=81, debtor:=10, creditor:=20, surety:=30, formation:=.writtenAgreement,
     effectiveFrom:=5, scope:=.specified 7, totalPaymentLimit:=some 1,
     covers:=fun z => z == .damages}
  ⟨⟨b,t 4,none⟩,⟨⟨b,t 10,[⟨.term,9⟩]⟩,⟨a,9,true⟩,false,k,[],false⟩,
   .paid,⟨p,.document 51,[b],[51],t 5,0⟩,none⟩


def first (o : Object) : Parts.Part :=
  ⟨⟨⟨60,51,t 8,⟨7,10,20,o,1⟩⟩,9,true⟩,false,⟨59,51,t 9,⟨20,7,60,.yes⟩⟩⟩
def splitAct := actFile (.contribution 41) 2 1
def p1 := first (.contribution 41)
def splitService := actFile (.service 41) 2 1

def before := signal splitAct 11 15
def after := signal splitAct 13 14
def letters := box [before,after]
def owe : Duty := ⟨splitAct.notice,t 12⟩
def read (v : Accepted.Completion.Scope) (s : Mail) :=
  (inspect v .yes splitAct [p1] s).map fun y =>
    (y.state,y.duty,y.observed.map Prod.fst,y.mail.map fun r => r.mail.map Prod.fst)

theorem replay :
    Parts.chain splitAct [p1] = false ∧ Parts.inspect quote splitAct [p1] letters = [] ∧
    ByAct.inspect quote splitAct .ordinary letters = [] ∧
    Parts.total splitAct [p1] = 2 ∧ (Parts.last splitAct).file.debt.units = 1 ∧
    splitAct.file.debt.units = 2 ∧
    read quote (empty 9) = [] ∧ read quote (empty 11) = [(.noConclusion,none,[],none)] ∧
    read quote (empty 12) = [(.ended,some owe,[],some [])] ∧
    read quote letters = [(.ended,some owe,[before,after],some [after])] ∧
    read author letters = read quote letters ∧
    read .delivery letters =
      [(.ended,some ⟨splitAct.notice,t 10⟩,[before,after],some [before,after])] ∧
    (inspect quote .yes splitService [first (.service 41)] letters).map (·.duty) =
      [some ⟨splitService.notice,t 12⟩] := by
  repeat' first | apply And.intro | rfl

def alien := {p1 with goods:={p1.goods with act:={p1.goods.act with
  what:={p1.goods.act.what with recipient:=30}}}}
def repeatKey := {p1 with reply:={p1.reply with uid:=splitAct.act.uid}}
def wrong := {p1 with reply:={p1.reply with what:={p1.reply.what with forEvent:=61}}}
def back (p : Parts.Part) := inspect quote .yes splitAct [p] letters
def part (n : Nat) := inspect quote .yes (actFile (.contribution 41) n 1) [p1] letters

theorem failures :
    inspect quote .no splitAct [p1] letters = [] ∧
    inspect quote .unknown splitAct [p1] letters = [] ∧
    inspect quote .yes splitAct [p1,p1] letters = [] ∧
    part 3 = [] ∧ part 1 = [] ∧ back alien = [] ∧ back repeatKey = [] ∧
    back wrong = [] ∧ back {p1 with faulty:=true} = [] ∧
    back (first (.work 41)) = [] ∧
    (inspect quote .yes {splitAct with stopped:=some (t 12)} [p1] letters).map (·.duty) =
      [none] ∧ (inspect quote .yes splitAct [p1]
        (box [signal (Parts.last splitAct) 13 14])).map (fun y => (y.duty,y.mail)) =
        [(some owe,none)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.NoticeService.ByAct.Pieces.Examples
