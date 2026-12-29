import Dogma.SavedByReceiptConsequences



set_option autoImplicit false
namespace Dogma.Foreign.SavedByReceipt.Tests
open Actor LeasePeril

def credit : Bond := ⟨71,17,53,.agreement,1,2,.doAct,.money 1,100⟩
def offer : Item Delivery := ⟨82,17,⟨8,0⟩,⟨71,3,2,.money 1,100⟩⟩
def rent : Lease :=
  ⟨1,3,2,41,41,71,17,⟨2,0⟩,⟨5,0⟩,false,⟨4,0⟩,⟨7,0⟩,⟨10,0⟩⟩

def file (s : List Source) (b := credit) (p := offer) (l := rent) : Input :=
  ⟨41,⟨l,b,p⟩,{frame := ⟨b,p,[],[]⟩,due := ⟨3,9⟩,excuseDelay := true,selectPerson := s}⟩

def x := file [.contract]
def view : View := ⟨.byRight,.enforced,.listed⟩
def letter : Note := ⟨83,17,⟨8,1⟩,⟨2,3,credit,82,.accept⟩⟩
def move : Move := ⟨⟨credit,offer,41⟩,some letter,true⟩
def refuse := {move with reply := some {letter with what := {letter.what with act := .decline}}}
def other := file [.contract] {credit with source := 54}
def both := [other,x]

def motive : Answer := ⟨true,some (3,41),true,false,false⟩
def success : Report := ⟨motive,true,true,true,true,true,⟨100,0,0⟩,true⟩
def endOfDay : Moment := ⟨8,9⟩




theorem witness (s : Source) (v : Reading) :
    let f := file [s]
    let w := {view with text := v}
    let z := Result.mk f (some letter) success
    grounds v (proposal f w) = [.loss] ∧
    evaluate f w.start w.stop v true true = motive ∧
    run [other,f] w move endOfDay = some z ∧
    (∀ y, History [other,f] w move endOfDay y ↔ y = z) ∧
    z.position = some ⟨some .accept,some true,none⟩ := by
  intro f w z
  have h : run [other,f] w move endOfDay = some z := by cases v <;> rfl
  refine ⟨by cases v <;> rfl,by cases v <;> rfl,h,?_,rfl⟩
  intro y
  rw [← run_iff,h,Option.some.injEq,eq_comm]

def answer (f : Input) (m := move) (t := endOfDay) (w := view) :=
  (run [f] w m t).map Result.report

def position (f : Input) (m : Move) :=
  (run [f] view m endOfDay).bind Result.position

def owing : Demand := ⟨2,1,.doAct,.money 1,100⟩

theorem refusals :
    position x refuse = some ⟨some .decline,some true,some owing⟩ ∧
    position (file []) refuse = some ⟨some .decline,some false,some owing⟩ ∧
    position x {move with reply := none} = some ⟨none,none,some owing⟩ ∧
    answer x refuse = some {success with received := false, effective := false, account := ⟨0,100,0⟩, saved := false} ∧
    answer (file []) = some {success with original := {motive with duty := true,saved := true}, canDecline := false} := by
  repeat' first | apply And.intro | rfl

def replyAt (t : Moment) : Move := {move with reply := some {letter with time := t}}
def atTime (m : Move) (t : Moment) := (run both view m t).map Result.report

theorem clock :
    run both view move ⟨7,9⟩ = none ∧
    (run both view move ⟨8,0⟩).bind Result.position = some ⟨none,none,some owing⟩ ∧
    atTime move ⟨8,0⟩ = some {success with received := false, effective := false, account := ⟨0,100,0⟩, saved := false} ∧
    atTime move ⟨8,1⟩ = some success ∧
    atTime (replyAt ⟨8,0⟩) endOfDay = atTime move ⟨8,0⟩ ∧
    atTime (replyAt ⟨9,9⟩) ⟨11,1⟩ = some success ∧
    atTime (replyAt ⟨10,0⟩) ⟨11,1⟩ = some {success with saved := false} ∧
    atTime (replyAt ⟨10,1⟩) ⟨11,1⟩ = some {success with saved := false} ∧
    atTime {move with causal := false} endOfDay = some {success with saved := false} := by
  repeat' first | apply And.intro | rfl

def early := file [.contract] credit offer {rent with letAt := ⟨3,0⟩}
def noPeril := {success with original := ⟨false,none,false,false,false⟩, canOffer := false, saved := false}

theorem readings (c : Cut) (v : Reading) :
    answer early move endOfDay ⟨c,.enforced,v⟩ = some success ∧
    answer early move endOfDay ⟨c,.rightArises,v⟩ = some noPeril ∧
    answer x move endOfDay ⟨.byBreach,.enforced,v⟩ = some noPeril ∧
    answer x move endOfDay ⟨.byRight,.enforced,v⟩ = some success := by
  cases v <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

def help := file []
def outside := {help with tender := {help.tender with
  assistance := [⟨3,1,true,true,true,.unknown⟩]}}
def listed : View := {view with start := .byBreach}
def examples : View := {listed with text := .examples}
def delayed := {help with tender := {help.tender with excuseDelay := false}}

theorem distinctReasons :
    grounds .listed (proposal outside listed) = [] ∧
    grounds .examples (proposal outside examples) = [.management] ∧
    (run [outside] listed refuse endOfDay).bind Result.position = none ∧
    (run [outside] examples refuse endOfDay).bind Result.position =
      some ⟨some .decline,some false,some owing⟩ ∧
    grounds .listed (proposal delayed view) = [.overdue,.loss] ∧
    grounds .listed (proposal delayed listed) = [.overdue] ∧
    (assess delayed listed true true).original = ⟨false,none,false,true,false⟩ := by
  repeat' first | apply And.intro | rfl

def amount (n : Nat) := {offer with what := {offer.what with units := n}}
def howMuch (n : Nat) :=
  answer (file [.contract] credit (amount n)) {move with address :=
    {move.address with offer := amount n}}

def defect := {x with tender := {x.tender with elsewhereDefective := true}}
def instruction : Item Order := ⟨79,17,⟨6,1⟩,⟨1,3,2,71,19,80,true,false⟩⟩
def ordered (uid : Nat) := {x with tender := {x.tender with frame :=
  {x.r with directions := [{instruction with uid := uid}]}}}



theorem zeroIsNotEnough :
    howMuch 99 = some {success with canOffer := false, account := ⟨99,1,0⟩,saved := false} ∧
    howMuch 100 = some success ∧
    (howMuch 0).map Report.saved = some false ∧
    (howMuch 101).map Report.saved = some false ∧
    answer defect = some ⟨motive,false,false,false,true,false,⟨100,0,0⟩,false⟩ ∧
    position defect move = none ∧
    answer (ordered 79) = some {success with original := {motive with loss := false}, saved := false} ∧
    answer (ordered 82) = none ∧ answer (ordered 83) = none := by
  repeat' first | apply And.intro | rfl

def reused := file [.contract] credit {offer with time := ⟨8,1⟩}
def different := file [.contract] credit {offer with uid := 84}
def changed := file [.contract] credit offer {rent with asset := 42,target := 42}
def wrong (a : PersonalOffer.Response) :=
  {move with reply := some {letter with what := a}}



theorem address :
    route [other,reused,different,changed,x] move.address = some x ∧
    run [x,other] view move endOfDay = run both view move endOfDay ∧
    run [other] view move endOfDay = none ∧
    run [x,x] view move endOfDay = none ∧
    run [x,early] view move endOfDay = none ∧
    run [changed] view move endOfDay = none ∧
    answer x (wrong {letter.what with debt := other.r.principal}) = atTime move ⟨8,0⟩ ∧
    answer x (wrong {letter.what with toWhom := 4}) = atTime move ⟨8,0⟩ ∧
    answer x (wrong {letter.what with byWhom := 4}) = atTime move ⟨8,0⟩ ∧
    answer x (wrong {letter.what with offer := 84}) = atTime move ⟨8,0⟩ ∧
    answer x {move with reply := some {letter with deal := 18}} = atTime move ⟨8,0⟩ ∧
    answer x {move with reply := some {letter with uid := 82}} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Foreign.SavedByReceipt.Tests
