import Dogma.ChannelGuarantee
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)

namespace Tests


def entry (key pos : Nat) (what : Life.Fact) : Life.Event := ⟨key,73,6,pos,what⟩
def payment (key pos payer receiver value : Nat) :=
  entry key pos (.paid payer receiver 22 value)
def cleared := payment 101 10 22 11 100
def twice := payment 102 12 44 11 100
def paper (value := 100) : Integrated.Document := ⟨803,⟨102,6,13,44,22,value⟩⟩
def instalment := payment 104 14 22 44 40
def close := payment 105 15 22 44 60
def credit (k : Nat) : Model.Recourse := ⟨k,102,.repeatRegress⟩
def back (key pos value : Nat) : DerivedReturn.Payout :=
  ⟨key,73,6,pos,102,105,11,22,value⟩
def request (es : List Life.Event) (rs : List Model.Recourse := [])
    (ds : List Integrated.Document := []) (ps : List DerivedReturn.Payout := [])
    (limit := 100) (ground : Option Bool := some true)
    (notified : Option Bool := some false) (other : Option Bool := some false)
    (stamp := 12) : Integrated.Request :=
  let events := entry 91 1 .opened :: entry 92 2 (.security 22 limit false) :: es
  let st : Model.Input := ⟨⟨⟨73,11,22,33,44,100,true⟩,6,events⟩,some 6,
    {Comparison.rules with reimbursements:=rs}⟩
  let f : E.Facts :=
    ⟨fun id => some ⟨6,if id=102 then stamp else 2,{refund:=ground}⟩,
     fun _ _ => some ⟨6,2,⟨some 6,some true⟩⟩⟩
  let know := fun id => some (E.Dated.mk 6 (if id=102 then stamp else 2)
    (Awareness.mk notified other))
  ⟨⟨st,f,know,{},[]⟩,ds,ps⟩
def start := request [cleared]
def openCost := request [cleared,twice]
def asked := request [cleared,twice] [] [paper]
def partPaid := request [cleared,twice,instalment] [credit 104] [paper]
def paid := request [cleared,twice,instalment,close] [credit 104,credit 105] [paper]
def restored (n : Nat) := {paid with payouts:=[back 106 16 n]}
def endCash := {paid with payouts:=[back 106 16 35,back 107 17 65]}
def viaK := request [cleared,twice,payment 108 14 11 44 100] [⟨108,102,.refund⟩]
def notice (a b : Nat) (post got : Dogma.Evidence) : Message :=
  ⟨101,73,22,44,⟨⟨6,a⟩,post⟩,some ⟨⟨6,b⟩,got⟩⟩
def packet (xs : List Message) : Packet := ⟨⟨6,80⟩,⟨.yes,.yes⟩,⟨.yes,.yes⟩,xs⟩
def silent := packet []
def slow1 := notice 21 27 .no .no
def slow2 := notice 23 25 .no .no
def delayed := packet [slow1,slow2]
def link : Link := ⟨101,102,.yes,false⟩
def askFor (v := FilingReview.Reading.receipt1238) (how := Basis.both)
    (act := Trigger.delivery) (test := Test.literal) : Question :=
  ⟨101,[⟨102,.yes,false⟩],⟨⟨act,test⟩,.fullDocument,v⟩,.each,how⟩
def q := askFor .receipt1238
def namedDuty : Duty := ⟨cleared,22,44⟩

def firstGood := notice 11 13 .yes .yes
def lateSecond := notice 14 19 .no .no
def wrongRecipient := {firstGood with recipient:=33}
def gotHole (s : Packet) := {s with delivered:=⟨.yes,.unknown⟩}
def sentHole (s : Packet) := {s with sent:=⟨.yes,.unknown⟩}
def costs := request [cleared,payment 102 12 44 11 35,payment 109 24 44 11 65] (notified:=none)
def x1 := notice 11 27 .yes .no
def x2 (v : Dogma.Evidence) := notice 13 18 .yes v
def crossed (v : Dogma.Evidence) := packet [x1,x2 v]
def twoFees (how := Basis.atExpense) : Question :=
  {q with costs:=[⟨102,.yes,false⟩,⟨109,.yes,false⟩],basis:=how}
def atCost := twoFees .atExpense
def splitMenu := (false,[Path.refund],[(102,35,true,true),(109,65,true,false)])
def bothFees := (true,[Path.refund,Path.repeatRegress],[(102,35,true,true),(109,65,true,true)])

def version (i s) (f := q) :=
  (examine i s f).2.toOption.bind fun p => p.2.toOption
def paths (i s) (f := q) :=
  (version i s f).map fun ts => ts.map fun t =>
    (t.breach,t.together,t.expenses.map fun x =>
      (x.event.source,x.expense,x.event.permitted.refund,x.event.permitted.regress))
def result (i s) (f := q) :=
  (version i s f).map fun ts => ts.map fun t =>
    t.expenses.map fun x => (x.event.decision,x.event.received,x.event.paid)
def available (i s) (p : Path) (f := q) :=
  (inquire i s f p).toOption.bind fun y => y.2.toOption
def both100 := (true,[Path.refund,Path.repeatRegress],[(102,100,true,true)])
def blocked100 := (false,([] : List Path),[(102,100,false,false)])
def dispatch (t := Test.literal) := askFor .receipt1238 .both .dispatch t
def blankDispatch := dispatch .literal
def letter := {firstGood with got:=none}
def posted := packet [letter]
def opp (x : Option Bool) := request [cleared,twice] (ground:=x)
def conflicted := {silent with sent:=⟨.conflict,.unknown⟩}
def noDispatch := {silent with sent:=⟨.yes,.no⟩}
def unknownEnd := {sentHole silent with delivered:=⟨.unknown,.yes⟩}
end Tests
end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
