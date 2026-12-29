import Dogma.FutureWholeTransfer
import Dogma.FutureDraftTests




set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000
namespace Dogma.Cession.Prospect.FutureDescription.Whole.Examples
open Individual Named.General.Sums
open Replay (day known pay)

def terms : Agreement := {id:=90,seller:=3,buyer:=6,agreed:=day 1,waitUntil:=some (day 8)}
def way := Draft.Cases.price100
def version (w : Way) : Version := ⟨90,day 1,none,some true,w⟩
def doc (c : Words) (w := way) : Document := ⟨terms,some 31,[],true,[(version w,c)],true⟩
def a := Factory.bill ⟨201,31,day 4,⟨17,94,3,2,1,100,day 14⟩⟩
def b := {a with born:=day 6,right:={a.right with b:={a.right.b with key:=18}}}
def story (t : Nat) (n := 23) (xs := [a,b]) : History :=
  ⟨some (day 4),none,known xs [pay 17 31 2 n (day t) 310],day 9⟩
def req : Request := ⟨day 8,true,100⟩
def a4 : Pick := ⟨.birth,day 4,a⟩
def b6 : Pick := ⟨.birth,day 6,b⟩
def b8 : Pick := ⟨.transfer,day 8,b⟩
def receipt (d : Document) (h : History) (r := req) :=
  (delivery d h r).map fun z =>
    (pair z.1,z.2.atStart,z.2.acquired,z.2.part.acquired.b.key,z.2.part.acquired.b.creditor,
      z.2.part.acquired.b.units,z.2.part.prior.b.units)

def from17 := some ((31,17),Origin.mk 3 (day 4),Origin.mk 6 (day 8),17,6,77,0)
def from18 := some ((31,18),Origin.mk 3 (day 6),Origin.mk 6 (day 8),18,6,100,0)

def births := doc .onBirth
def first := doc .firstBirth
def onMove := doc .onTransfer
def silent := doc .unstated

theorem originalText :
    Draft.rule (file {silent with pages:=[]}) = .ok () ∧
    read {silent with pages:=[]} = .stop (.fails .missing) ∧
    read {silent with textComplete:=false} = .stop (.ask .original) ∧
    read {silent with pages:=[({version way with assented:=none},.onBirth)]} =
      .stop (.ask .assent) ∧
    read (doc .onBirth (.words {seller:=3} .nominal .live)) = .stop (.fails .empty) ∧
    read (doc .onBirth .onlyLive) = .ok (.onlyLive,.onBirth) ∧
    read {silent with sources:=[⟨3,31,day 1⟩]} = .stop (.ask .chronology) ∧
    read {silent with sourcesComplete:=false} = .stop (.ask .origin) ∧
    read {silent with pages:=[({version way with first:=day 2},.firstBirth)]} =
      .stop (.fails .missing) ∧
    read {silent with pages:=[(version way,.onBirth),(version way,.onTransfer)]} =
      .stop (.ask .versions) ∧
    read {silent with pages:=silent.pages ++ [({version way with first:=day 2},.onTransfer)]} =
      .ok (way,.unstated) := by
  repeat' first | apply And.intro | rfl


theorem twoDates :
    options births (story 5) = [a4,b6] ∧
    options onMove (story 5) = [b8] ∧
    options silent (story 5) = [a4,b6,b8] ∧
    possible silent (story 5) = true ∧ clear silent (story 5) = true ∧
    subject births (story 5) = none ∧ selection silent (story 5) = none ∧
    delivery silent (story 5) req = none ∧
    (title (view silent (story 5) a) .birth req).map (·.part.acquired.b.units) = some 77 ∧
    (title (view silent (story 5) b) .birth req).map (·.part.acquired.b.units) = some 100 ∧
    title (view silent (story 5) a) .transfer req = none := by
  repeat' first | apply And.intro | rfl

theorem noTwo (r : Request) : delivery silent (story 5) r = none := by
  have xs := twoDates.2.2.1
  exact cannotCombine _ _ a4 b6
    ((options_iff ..).mp (by rw [xs]; simp))
    ((options_iff ..).mp (by rw [xs]; simp)) (by decide) r

theorem concretise :
    selection first (story 5) = some (day 4,a) ∧ receipt first (story 5) = from17 ∧
    selection onMove (story 5) = some (day 8,b) ∧ receipt onMove (story 5) = from18 ∧
    receipt first (story 5) {req with units:=30} =
      some ((31,17),⟨3,day 4⟩,⟨6,day 8⟩,17,6,30,47) ∧
    receipt first (story 5) {req with cut:=day 7} = none ∧
    receipt onMove (story 5) {req with permitted:=false} = none ∧
    (review first (story 5) {req with permitted:=false}).object = some a ∧
    options silent (story 5 23 [b,a]) = [b6,a4,b8] ∧
    selection silent (story 5 23 [b,a]) = none ∧
    receipt first (story 5 23 [b,a]) = from17 ∧
    receipt onMove (story 5 23 [b,a]) = from18 := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    (∃ u, Justified first (story 5) req a4 u ∧
      exactDelivery first (story 5) req = some (day 4,a,u) ∧
      u.acquired.date = day 8 ∧ u.part.acquired.b.units = 77) ∧
    (∃ u, Justified onMove (story 5) req b8 u ∧
      exactDelivery onMove (story 5) req = some (day 8,b,u) ∧
      u.acquired.date = day 8 ∧ u.part.acquired.b.units = 100) := by
  constructor
  · let u := (title (view first (story 5) a) .birth req).get (by rfl)
    have e : exactDelivery first (story 5) req = some (day 4,a,u) := rfl
    exact ⟨u,(routes_iff ..).mp (by exact List.Mem.head _),e,rfl,rfl⟩
  · let u := (title (view onMove (story 5) b) .transfer req).get (by rfl)
    have e : exactDelivery onMove (story 5) req = some (day 8,b,u) := rfl
    exact ⟨u,(routes_iff ..).mp (by exact List.Mem.head _),e,rfl,rfl⟩

def answers (d : Document) (h : History) := (trail d h).map Prod.snd

theorem shift :
    options births (story 6) = [a4] ∧
    answers births (story 6) = [.ok (),.stop (.ask .order)] ∧
    subject births (story 6) = none ∧
    options births (story 7) = [a4] ∧
    answers births (story 7) = [.ok (),.stop (.fails .multiple)] ∧
    subject births (story 7) = none ∧
    receipt first (story 7) = from17 ∧ receipt onMove (story 7) = from18 ∧
    answers onMove (story 8) = [.stop (.ask .order),.stop (.ask .order)] ∧
    options onMove (story 8) = [] ∧
    receipt first (story 8) = none ∧ subject first (story 8) = some a := by
  repeat' first | apply And.intro | rfl

def gate4 := {onMove with terms:={terms with waitUntil:=some (day 4)}}
def now := {silent with terms:={terms with waitUntil:=none}}

theorem datesVary :
    options gate4 (story 5) = [⟨.transfer,day 4,a⟩,⟨.transfer,day 6,b⟩] ∧
    subject gate4 (story 5) = none ∧
    options gate4 (story 7) = [⟨.transfer,day 4,a⟩] ∧
    options now (story 5 23 [a]) = [a4,⟨.transfer,day 4,a⟩] ∧
    selection now (story 5 23 [a]) = some (day 4,a) ∧
    (delivery now (story 5 23 [a]) req).map (·.2.acquired.date) = some (day 4) ∧
    answers {onMove with terms:={terms with special:=.unspecified}} (story 5) =
      [.stop (.ask .date),.stop (.ask .date)] := by
  repeat' first | apply And.intro | rfl




theorem extinguished :
    selection first (story 5 100) = some (day 4,a) ∧
    delivery first (story 5 100) req = none ∧
    receipt onMove (story 5 100) = from18 ∧
    options births (story 5 100) = [a4,b6] ∧
    delivery births (story 5 100) req = none ∧
    (title (view births (story 5 100) b) .birth req).isSome = true ∧
    (title (view births (story 5 100) a) .birth req).isSome = false := by
  repeat' first | apply And.intro | rfl

def other := Way.words {seller:=3,deal:=some 31,key:=some 18} .nominal .live
def oldNominal := Way.words {seller:=3,deal:=some 31,quantity:=some 100} .nominal .live
def absentBook := {story 5 with book:={(story 5).book with complete:=false}}
def wrongWire := {story 5 with book:=known [a,b] [pay 17 32 2 23 (day 5) 310]}

theorem attacks :
    answers (doc .firstBirth other) (story 5) = [.stop (.fails .noMatch)] ∧
    options (doc .firstBirth other) (story 5) = [] ∧
    options (doc .onBirth other) (story 5) = [b6] ∧
    answers (doc .onTransfer oldNominal) (story 5) =
      [.stop (.fails .multiple),.stop (.fails .multiple)] ∧
    selection (doc .onTransfer oldNominal) (story 5 100) = some (day 8,b) ∧
    answers first absentBook = [.stop (.ask .ledger)] ∧
    options first wrongWire = [a4] ∧ delivery first wrongWire req = none ∧
    answers onMove wrongWire = [.stop (.ask .ledger),.stop (.ask .ledger)] ∧
    options {first with project:=some 32} (story 5) = [] ∧
    consistent {first with sources:=[⟨3,31,day 3⟩]} (story 5) = false ∧
    selection {first with sources:=[⟨3,31,day 3⟩]} (story 5) = none ∧
    answers first {story 5 with obligationBorn:=none} = [.stop (.ask .origin)] := by
  repeat' first | apply And.intro | rfl

def alone := story 5 23 [a]
def justB : History := ⟨some (day 4),none,known [b],day 9⟩
theorem family :
    read births = .ok (way,.onBirth) ∧
    suitable births [] = false ∧
    subject births alone = some a ∧ subject births justB = some b ∧
    suitable births [alone,justB] = true ∧
    suitable births [alone,story 5] = false ∧
    suitable first [alone,story 5,story 5 100] = true ∧
    suitable onMove [story 5,story 7] = true ∧
    suitable onMove [story 5,story 8] = false := by
  repeat' first | apply And.intro | rfl

theorem failedGeneralisation :
    Suitable births (fun h => h ∈ [alone,justB]) ∧
    ¬ Suitable births (fun h => h ∈ [alone,story 5]) := by
  rw [← family_iff,← family_iff]
  exact ⟨rfl,by intro v; cases v⟩

def lookup := doc .unstated (.register 31 9)
def entry (t : Moment) (n := 17) : Entry := ⟨90,9,31,n,t,day 9⟩
def noted (t : Moment) (n := 17) := {story 5 with entry:=some (entry t n)}



theorem cell :
    options lookup (noted (day 4)) = [a4,⟨.transfer,day 8,a⟩] ∧
    subject lookup (noted (day 4)) = some a ∧
    selection lookup (noted (day 4)) = none ∧
    receipt lookup (noted (day 4)) = from17 ∧
    (routes lookup (noted (day 4)) req).length = 2 ∧
    options lookup (noted ⟨4,1⟩) = [⟨.transfer,day 8,a⟩] ∧
    selection lookup (noted (day 8)) = some (day 8,a) ∧
    receipt lookup (noted (day 8)) = from17 ∧
    receipt lookup (noted (day 8) 18) = from18 ∧
    options lookup (noted ⟨8,1⟩) = [] ∧
    answers (doc .firstBirth (.register 31 9)) (noted (day 8)) = [.stop (.fails .late)] ∧
    answers (doc .firstBirth (.register 31 9)) {noted (day 4) with seen:=day 8} =
      [.stop (.ask .proof)] ∧
    answers (doc .firstBirth (.register 31 9)) (story 5) = [.stop (.ask .entry)] ∧
    answers (doc .firstBirth (.register 31 9))
      {story 5 with entry:=some {entry (day 4) with deal:=32}} = [.stop (.ask .source)] := by
  repeat' first | apply And.intro | rfl



theorem oldCase :
    let d := {silent with terms:=Draft.Cases.intent.terms}
    let h : History := ⟨some (day 3),none,
      known [Draft.Cases.a,Draft.Cases.c] [Draft.Cases.firstCash],day 7⟩
    file d = Draft.Cases.intent ∧
    view d h Draft.Cases.a = Draft.Cases.later Draft.Cases.a [Draft.Cases.a,Draft.Cases.c] ∧
    options d h = [⟨.birth,day 3,Draft.Cases.a⟩,⟨.birth,⟨4,1⟩,Draft.Cases.c⟩,
      ⟨.transfer,day 5,Draft.Cases.c⟩] ∧
    selection d h = none ∧ delivery d h ⟨day 5,true,100⟩ = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def amounts (d : Document) (h : History) :=
  (review d h req).alternatives.map fun z =>
    (z.1.date,pair z.1.claim,z.2.map fun u => (u.acquired.date,u.part.acquired.b.units))

theorem conditionalValues :
    amounts silent (story 5) =
      [(day 4,(31,17),some (day 8,77)),(day 6,(31,18),some (day 8,100)),
       (day 8,(31,18),some (day 8,100))] ∧
    amounts births (story 5 100) = [(day 4,(31,17),none),(day 6,(31,18),some (day 8,100))] ∧
    (review births (story 5 100) req).transfer = none ∧
    (review silent (story 5) req).object = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩



def fixed4 := {doc .onWaitDay with terms:=gate4.terms}
def lateBorn := {b with born:=day 9}

theorem fixedAndMoving :
    selection gate4 (story 5) = none ∧
    selection fixed4 (story 5) = some (day 4,a) ∧
    amounts fixed4 (story 5) = [(day 4,(31,17),some (day 4,100))] ∧
    options (doc .onWaitDay) (story 5 23 [a,lateBorn]) = [] ∧
    options onMove (story 5 23 [a,lateBorn]) = [⟨.transfer,day 9,lateBorn⟩] ∧
    delivery onMove (story 5 23 [a,lateBorn]) req = none ∧
    (delivery onMove (story 5 23 [a,lateBorn]) {req with cut:=day 9}).isSome = true := by
  repeat' first | apply And.intro | rfl

def series := doc .onTransfer (.words {seller:=3,series:=some 94} .nominal .live)
def label95 := story 5 23 [a,{b with series:=95}]

theorem labelOnly :
    receipt series label95 = from17 ∧
    selection series (story 5) = none ∧
    selection series {label95 with entry:=some (entry (day 9) 18)} = some (day 8,a) ∧
    selection series (story 5 23 [a,a]) = none ∧
    answers series (story 5 23 [a,a]) = [.stop (.ask .ledger),.stop (.ask .ledger)] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.FutureDescription.Whole.Examples
