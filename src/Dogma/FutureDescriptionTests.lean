import Dogma.FutureDescriptionReplay
import Dogma.FutureDescriptionTitle


set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 34000
namespace Dogma.Cession.Prospect.FutureDescription.Tests
open Individual Named.General.Sums Replay

def original (w : Way) : Version := ⟨91,day 1,none,some true,w⟩
def note (fixed : Nat) (received := 9) : Entry :=
  ⟨91,24,7,41,day fixed,day received⟩
def journal := known [x,rival] [Replay.payment 12 7]
def file (w : Way) : Input :=
  ⟨wait8,some (day 5),x,[original w],true,none,journal,day 9⟩

def clause := Way.register 7 24
def registered (n : Nat) : Input := {file clause with entry:=some (note n)}
def written (d : Description) := file (.words d .nominal .live)
def paid : Request := ⟨day 8,true,60⟩
def result (i : Input) (r := Limit.transfer) := status (assess i r)
def yes : Result Unit := .ok ()
def late : Result Unit := .stop (.fails .late)
def portion (i : Input) (r := Limit.transfer) (req := paid) :=
  (title i r req).map fun u => (u.atStart.party,u.atStart.date,u.acquired.party,
    u.acquired.date,u.part.acquired.b.deal,u.part.acquired.b.key,
    u.part.acquired.b.units,u.part.prior.b.units)
def moved := some (3,day 5,6,day 8,7,41,48,0)

theorem dates :
    duty (registered 6) = .ok () ∧
    signed (registered 6) = .ok clause ∧
    compareLimits (registered 5) = (yes,yes) ∧
    compareLimits (registered 6) = (late,yes) ∧
    compareLimits {registered 6 with entry:=some (note 6 6)} = (late,yes) ∧
    compareLimits (registered 8) = (late,yes) ∧
    compareLimits (registered 9) = (late,late) ∧
    portion (registered 6) .birth = none ∧ portion (registered 6) = moved ∧
    portion (registered 5) .birth = moved ∧ portion (registered 8) = moved ∧
    portion (registered 9) = none := by
  repeat' first | apply And.intro | rfl


theorem proofDate :
    compareLimits {registered 5 with seen:=day 8} = (.stop (.ask .proof),.stop (.ask .proof)) ∧
    compareLimits {registered 6 with seen:=day 8} = (.stop (.ask .proof),.stop (.ask .proof)) ∧
    result (file clause) = .stop (.ask .entry) ∧
    result {registered 6 with entry:=some (note 6 5)} = .stop (.ask .chronology) ∧
    result {registered 5 with entry:=some {note 5 with fixed:=⟨5,1⟩}} .birth = late ∧
    result {registered 8 with entry:=some {note 8 with fixed:=⟨8,1⟩}} = late ∧
    portion {registered 5 with entry:=some (note 5 5)} .birth = moved := by
  repeat' first | apply And.intro | rfl

def added := {original clause with first:=day 2,assented:=none}
def uncertain := {original clause with assented:=none}
def onlyAdded := {registered 6 with versions:=[added]}
def lostOriginal := {onlyAdded with textComplete:=false}
def unclear := {registered 6 with versions:=[uncertain,added]}
def wrong := original (.words (contract 9) .nominal .live)

theorem additions :
    result lostOriginal = .stop (.ask .original) ∧
    result unclear = .stop (.ask .assent) ∧
    result onlyAdded = .stop (.fails .missing) ∧
    result {onlyAdded with versions:=[{added with assented:=some true}]} = .stop (.fails .missing) ∧
    result {onlyAdded with versions:=[{uncertain with assented:=some false}]} = .stop (.fails .missing) ∧
    result {onlyAdded with versions:=[{original clause with untilExcl:=some (day 1)}]} =
      .stop (.fails .missing) ∧
    result {onlyAdded with versions:=[original clause,wrong]} = .stop (.ask .versions) ∧
    result {onlyAdded with versions:=[original clause,added]} = yes ∧
    result {onlyAdded with versions:=[wrong,added]} = .stop (.fails .noMatch) ∧
    portion lostOriginal = none ∧ portion unclear = none ∧ portion onlyAdded = none := by
  repeat' first | apply And.intro | rfl



def compiled := byNumber (registered 6) .transfer (day 8) 7 41
def oldTitle (i : Input) := assign .strict .described compiled.clause i.book i.target
  paid.cut i.seen paid.permitted paid.units

theorem retrospective :
    oldTitle onlyAdded = oldTitle (registered 6) ∧ oldTitle unclear = oldTitle onlyAdded ∧
    oldTitle (registered 9) = oldTitle onlyAdded ∧
    (oldTitle onlyAdded).isSome = true ∧ title onlyAdded .transfer paid = none ∧
    title unclear .transfer paid = none ∧ title (registered 9) .transfer paid = none ∧
    title (registered 6) .transfer paid = oldTitle (registered 6) := by
  repeat' first | apply And.intro | rfl

def peer := Factory.bill (item 41 8 60 (day 6) (day 15))
def homonym := {registered 6 with book:=known [x,peer] [Replay.payment 12 7]}

theorem falseMatch :
    pair x ≠ pair peer ∧ ref x = ref peer ∧
    portion homonym = moved ∧
    result {homonym with entry:=some {note 6 with deal:=8}} = .stop (.ask .source) ∧
    result {homonym with entry:=some {note 6 with document:=92}} = .stop (.ask .source) ∧
    result {homonym with entry:=some {note 6 with cell:=23}} = .stop (.ask .source) ∧
    result {homonym with entry:=some {note 6 with number:=42}} = .stop (.fails .noMatch) ∧
    result {homonym with target:=peer,obligationBorn:=some (day 6)} = .stop (.fails .other) ∧
    result {written {seller with key:=some 41} with book:=homonym.book} =
      .stop (.fails .multiple) := by
  refine ⟨by decide,?_⟩
  repeat' first | apply And.intro | rfl

def plain := {written seller with book:=oneSale}
def sole := {file .onlyLive with book:=oneSale}
def stranger := written (contract 8)

theorem againstCoincidence :
    result plain = .stop (.fails .empty) ∧ result sole = yes ∧
    result {sole with textComplete:=false} = .stop (.ask .original) ∧
    result {sole with book:={oneSale with complete:=false}} = .stop (.ask .ledger) ∧
    result {sole with book:=known [x,x]} = .stop (.ask .ledger) ∧
    compareLimits (written (price 60)) = (yes,.stop (.fails .multiple)) ∧
    portion (written (price 60)) .birth = moved ∧
    result stranger = .stop (.fails .other) ∧ portion stranger = none ∧
    choice (clauseId 8) journal (day 8) = some (8,42,day 8,60,0) ∧
    result {stranger with target:=rival,obligationBorn:=some (day 6)} = yes := by
  repeat' first | apply And.intro | rfl

theorem separateTitle :
    result (registered 6) = yes ∧
    portion (registered 6) .transfer {paid with permitted:=false} = none ∧
    portion (registered 6) .transfer {paid with cut:=day 7} = none ∧
    portion (registered 6) .transfer {paid with units:=20} = some (3,day 5,6,day 8,7,41,20,28) ∧
    result {registered 5 with book:=withCash 60 7} .birth = yes ∧
    portion {registered 5 with book:=withCash 60 7} .birth = none ∧
    result {registered 5 with book:=withCash 60 8} = .stop (.ask .order) ∧
    portion (registered 6) = moved := by
  repeat' first | apply And.intro | rfl

def immediateFile := {registered 5 with terms:=now}
def uncertainDate := {registered 5 with terms:={wait8 with special:=.unspecified}}

theorem scopeAndLaw :
    duty {registered 6 with obligationBorn:=none} = .stop (.ask .origin) ∧
    duty {registered 6 with obligationBorn:=some (day 0)} = .stop .outside ∧
    duty {registered 6 with obligationBorn:=some (day 1)} = .stop (.ask .chronology) ∧
    duty {registered 6 with obligationBorn:=some (day 6)} = .stop (.ask .chronology) ∧
    compareLimits immediateFile = (yes,yes) ∧
    compareLimits {immediateFile with entry:=some (note 6)} = (late,late) ∧
    portion immediateFile = some (3,day 5,6,day 5,7,41,60,0) ∧
    compareLimits uncertainDate = (yes,.stop (.ask .date)) ∧
    portion uncertainDate .birth = none := by
  repeat' first | apply And.intro | rfl



theorem commonSuccess : Common (registered 6) .transfer compiled := by
  have h := (assess_iff (registered 6) .transfer compiled).mp rfl
  exact ⟨h.1,h.2.1⟩

def byEight : Test := ⟨.described,clauseId 8⟩

theorem commonFailure : Common stranger .transfer byEight := by
  refine ⟨⟨(duty_iff _).mp rfl,.words (contract 8) .nominal .live,
    (signed_iff ..).mp rfl,day 8,rfl,(prepare_iff ..).mp rfl⟩,(reliable_iff ..).mp rfl⟩

theorem exactComparison :
    title (registered 6) .transfer paid = oldTitle (registered 6) ∧
    title stranger .transfer paid =
      assign .strict .described (clauseId 8) journal x (day 8) (day 9) true 60 ∧
    (title stranger .transfer paid).map (fun u => (x,u)) ≠
      choose .strict .described (clauseId 8) journal (day 8) (day 9) true 60 := by
  refine ⟨previousAnswer _ _ _ _ commonSuccess,previousAnswer _ _ _ _ commonFailure,?_⟩
  intro e
  have k := congrArg Option.isSome e
  change false = true at k
  contradiction

def withRecord (b : Bool) (fixed observed : Nat) :=
  (title {registered fixed with seen:=day observed} (if b then .birth else .transfer) paid).map
    fun u => (u.atStart.date,u.acquired.date,u.part.acquired.b.units)



theorem recordComparison :
    withRecord true 5 8 = registration true 5 8 ∧
    withRecord true 5 9 = registration true 5 9 ∧
    withRecord true 6 9 = registration true 6 9 ∧
    withRecord false 6 9 = registration false 6 9 ∧
    withRecord false 8 9 = registration false 8 9 ∧
    withRecord false 9 9 = registration false 9 9 := by
  obtain ⟨_,_,_,_,_,_,a,b,c,d,e,f⟩ := agreementAndDates
  refine ⟨Eq.trans ?_ a.symm,Eq.trans ?_ b.symm,Eq.trans ?_ c.symm,
    Eq.trans ?_ d.symm,Eq.trans ?_ e.symm,Eq.trans ?_ f.symm⟩ <;> rfl

end Dogma.Cession.Prospect.FutureDescription.Tests
