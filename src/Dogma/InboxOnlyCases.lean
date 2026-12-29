import Dogma.InboxQuote
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 40000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
open Life Life.Ledger Mixed Revision Integrated Common
open ReturnToDebtor (claim arose)

namespace Cases



def row (pos : Nat) (f : Life.Fact) : Life.Event := ⟨pos,17,1,pos,f⟩
def selfPaid := row 10 (.paid 2 1 2 100)
def extra := row 20 (.paid 4 1 2 100)
def applyFor (n : Nat) : Integrated.Document := ⟨130,⟨20,1,30,4,2,n⟩⟩
def first := row 40 (.paid 2 4 2 40)
def last := row 50 (.paid 2 4 2 60)
def mark (id : Nat) (route : Path := .repeatRegress) : Model.Recourse := ⟨id,20,route⟩
def restore (pos n : Nat) : DerivedReturn.Payout := ⟨pos,17,1,pos,20,50,1,2,n⟩

def history (rows : List Event) (marks : List Model.Recourse := [])
    (docs : List Integrated.Document := []) (back : List DerivedReturn.Payout := [])
    (limit := 100) (ret : Option Bool := some true)
    (heard : Option Bool := some false) (knows : Option Bool := some false) :
    Integrated.Request :=
  let xs := row 1 .opened :: row 2 (.security 2 limit false) :: rows
  let story : Model.Input := ⟨⟨⟨17,1,2,3,4,100,true⟩,1,xs⟩,some 1,
    {Comparison.rules with reimbursements:=marks}⟩
  let facts : E.Facts := ⟨fun _ => some ⟨1,20,{refund:=ret}⟩,
    fun _ _ => some ⟨1,20,⟨some 1,some true⟩⟩⟩
  let info := fun (_ : EventId) => some (E.Dated.mk 1 20 (Awareness.mk heard knows))
  ⟨⟨story,facts,info,{},[]⟩,docs,back⟩

def at10 := history [selfPaid]
def at20 := history [selfPaid,extra]
def at30 := history [selfPaid,extra] [] [applyFor 100]
def at40 := history [selfPaid,extra,first] [mark 40] [applyFor 100]
def at50 := history [selfPaid,extra,first,last] [mark 40,mark 50] [applyFor 100]
def at60 := {at50 with payouts:=[restore 60 35]}
def at70 := {at50 with payouts:=[restore 60 35,restore 70 65]}

def slow (a b : Nat) := Message.mk 10 17 2 4 ⟨⟨1,a⟩,.no⟩ (some ⟨⟨1,b⟩,.no⟩)
def late := Packet.mk ⟨1,80⟩ ⟨.yes,.yes⟩ ⟨.yes,.yes⟩ [slow 17 25, slow 18 26]
def q (r := FilingReview.Reading.receipt1238) : Question :=
  ⟨10,[⟨20,.yes,false⟩],⟨⟨.delivery,.literal⟩,.fullDocument,r⟩,.each,.both⟩
def piece (n : Nat) (w := What.restitution) : Part := ⟨20,2,1,w,n⟩
def query (i : Integrated.Request) (parts : List Part)
    (v := Rule.exclusive) (r := FilingReview.Reading.receipt1238) (s := late) :=
  ((explainAll i s (q r) v parts).2.toOption.bind fun u => u.2.toOption).map fun a =>
    (a.answer,a.records.map fun z => (z.parts,z.jointly))



def answerAt (v : Bool) (xs : List Finding) :=
  some (Evidence.ofOption (some v),[(xs,v)])

def left35 := {at50 with payouts:=[restore 60 65]}
def left1 := {at50 with payouts:=[restore 60 99]}

theorem sameTwoLetters :
    ReturnToDebtor.report at50 late (q .receipt1238)=.error .several ∧
    query at50 [piece 100]=answerAt true [.includePart 0] ∧
    query at50 [piece 101]=answerAt false [.over 100] ∧
    query at60 [piece 65]=answerAt true [.includePart 0] ∧
    query at60 [piece 66]=answerAt false [.over 65] ∧
    query at70 [piece 1]=answerAt false [.satisfied] := by
  repeat' first | apply And.intro | rfl

theorem sameSum :
    query left35 [piece 35]=answerAt true [.includePart 0] ∧
    query left35 [piece 35 .substituteLosses]=answerAt false [.excluded] ∧
    query left35 [piece 35 .substituteLosses] .object=answerAt false [.outside] ∧
    query left35 [piece 35 .substituteRecourse]=answerAt false [.excluded] ∧
    query left35 [piece 35 .independent]=answerAt false [.separate] ∧
    query left35 [piece 35 .independent] .object=answerAt false [.separate] ∧
    query left35 [piece 0]=answerAt false [.noAmount] := by
  repeat' first | apply And.intro | rfl

theorem sameOrigin :
    query at60 [piece 35,piece 35]=answerAt false [.includePart 30,.includePart 30] ∧
    query at60 [piece 35,piece 30]=answerAt true [.includePart 30,.includePart 35] ∧
    query at50 [piece 35,piece 35]=answerAt true [.includePart 65,.includePart 65] ∧
    query left1 [piece 1]=answerAt true [.includePart 0] ∧
    query left1 [piece 1,piece 1]=answerAt false [.includePart 0,.includePart 0] ∧
    query left1 [piece 1,piece 1,piece 1]=
      answerAt false [.includePart 0,.includePart 0,.includePart 0] ∧
    query left1 [{piece 1 with origin:=10}]=answerAt false [.noSource] ∧
    query left1 [{piece 1 with origin:=50}]=answerAt false [.noSource] ∧
    query left1 [{piece 1 with against:=3}]=answerAt false [.wrongParties] ∧
    query left1 [{piece 1 with fromDebtor:=4}]=answerAt false [.wrongParties] := by
  repeat' first | apply And.intro | rfl

theorem beforeAndAfter :
    query at20 [piece 35]=answerAt false [.unresolved .unchosen] ∧
    query at30 [piece 35]=answerAt false [.unresolved .pending] ∧
    query at30 [piece 35] .exclusive .filing1239=answerAt true [.includePart 65] ∧
    query at40 [piece 35]=answerAt false [.unresolved (.partialReceipt 40 100)] ∧
    query at40 [piece 35] .exclusive .proportional=answerAt true [.includePart 5] ∧
    query at40 [piece 35] .exclusive .firstReceipt=answerAt true [.includePart 65] ∧
    query at40 [piece 35] .exclusive .fullReceipt=answerAt false [.unresolved .pending] ∧
    query at60 [piece 35] .exclusive .receipt1238 {late with mail:=[slow 12 13]}=
      some (.conflict,[]) := by
  repeat' first | apply And.intro | rfl

end Cases

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
