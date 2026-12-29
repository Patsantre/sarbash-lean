import Dogma.CessionReceiptBalance
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 20000
namespace Dogma.Cession.Mail.Trials
open Cession.Trials Cession.Archive Mail.Archive
def report (ns : List Letter) (p : Person) (n := 40) (ps : List Paper := []) :=
  receipts bare (inbox ns .writing ps) endDay [changeOf m,payAt 30 p n 9 2]
def view (ns : List Letter) (p : Person) (n := 40) (ps : List Paper := []) :=
  (report ns p n ps).2.map fun q => q.2.map fun f =>
    (f.event.what.recipient,f.capacity,f.actualHolder,f.notifiedPayee,
      f.missing.map Move.id,f.credited,f.unapplied,f.balance)

def earlierAccount (p : Person) := do
  let s ← series 100 [sentByNew] [] [toRow 30 p 40 9 2]
  match s.atTime (clock endDay) with
  | .ok z => some (z.account.misdirected,z.account.otherUnapplied,z.account.remaining)
  | _ => none

theorem toWhom :
    wait (inbox [sentByNew]) ⟨9,2⟩ m=true ∧
    view [sentByNew] 3=some [(3,.previous,6,6,[11],0,40,100)] ∧
    view [sentByNew] 5=some [(5,.outsider,6,6,[11],0,40,100)] ∧
    view [sentByNew] 6=some [(6,.holder,6,6,[11],40,0,60)] ∧
    earlierAccount 3=some (40,0,100) ∧ earlierAccount 5=some (0,40,100) ∧
    earlierAccount 6=some (0,0,60) ∧
    view [sentByNew] 6 105=some [(6,.holder,6,6,[11],100,5,0)] ∧
    view [sentByNew] 6 40 [contract]=some [(6,.holder,6,6,[11],40,0,60)] ∧
    view [sentByNew] 6 40 [{contract with arrived:=⟨9,1⟩}]=some [(6,.holder,6,6,[],40,0,60)] ∧
    view [x] 3=some [(3,.previous,6,6,[],0,40,100)] ∧
    view [] 3=some [(3,.previous,6,3,[],40,0,60)] := by
  repeat' first | apply And.intro | rfl

def foreignLetter := letter {m with deal:=58} 3 8 1
def lostDeal := do
  let bad ← series 100 [] [] [toRow 30 3 100 9 2]
  observe (some {bad with base:={bad.base with notices:=[toNote foreignLetter]}})

theorem authentic :
    toNote foreignLetter=toNote (letter m 3 8 1) ∧
    lostDeal=some (6,6,100,[]) ∧ admitted [] [foreignLetter]=[] ∧
    once [foreignLetter]=some (6,3,0,[]) ∧
    firstPaid [foreignLetter]=some (6,3,0,0,100,0) ∧
    once [letter m 3 8 1]=some (6,6,100,[]) ∧
    admitted [u,v] [letter {u with old:=3} 3 8 1]=[] ∧
    admitted [u,v] [letter {u with key:=8} 6 8 1]=[] := by
  repeat' first | apply And.intro | rfl

theorem simultaneity :
    let same := letter m 3 9 2
    once [same]=some (6,6,100,[]) ∧ view [same] 3=none ∧
    (report [same] 3).1=[⟨30,17,⟨9,2⟩,⟨7,2,3,.money 1,40⟩⟩] ∧
    view [letter m 3 9 1] 3=some [(3,.previous,6,6,[],0,40,100)] ∧
    view [letter m 3 9 3] 3=some [(3,.previous,6,3,[],40,0,60)] := by
  repeat' first | apply And.intro | rfl

theorem eachHolder :
    let xs := [payAt 33 3 20 4 2,changeOf m,payAt 31 6 30 5 3,changeOf u,
      payAt 32 6 20 9 0,payAt 30 7 10 10 0]
    ((receipts bare (inbox [x,y]) endDay xs).2.map fun z => z.2.map fun l =>
      (l.event.what.recipient,l.actualHolder,l.capacity,l.credited,l.balance))=
      some [(3,3,.holder,20,80),(6,6,.holder,30,50),(6,7,.previous,0,50),(7,7,.holder,10,40)] := by
  rfl
end Dogma.Cession.Mail.Trials
