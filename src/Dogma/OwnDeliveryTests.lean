import Dogma.OwnDeliveryBridge
import Dogma.CessionOwnCostTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8500

namespace Dogma.Cession.OwnDelivery.Tests
open Defence Defence.Failure Redress
open Defence.Failure.Tests (block move harm found sent)
open Defence.Trials (right)
open Mail.Trials (inbox letter changeOf u endDay)
open Cession.Trials (m)


def msg := inbox [letter m 6 5 3]
def goods := {right with b := {right.b with object := .thing 75}}
def loss := {harm with units := 13}
def event : DefaultTime.Block := ⟨7,17,6,2,⟨5,4⟩,some ⟨6,1⟩,.omission .terms true⟩
def file (r : Right) : File := ⟨r,msg,[move],block,52,event,r.b.object,[]⟩
def supply := file goods
def cash := file right
def owed (r : Right) : Bond := {r.b with creditor := 6}
def topic (r : Right) : Cooperate.Receiver.Matter := ⟨52,owed r,0,⟨5,4⟩⟩
def record (r : Right) (d := found .no) : Record := ⟨topic r,d⟩
def cost (r : Right) (l := loss) : Estimate := ⟨topic r,l,⟨7,1⟩⟩
def amount := some (cost goods)
def money : Bond := ⟨38,17,7,.derived 7,6,2,.doAct,.money 1,13⟩
def answer (r : Right) : Answer := ⟨some (owed r),true,some (6,2,.yes),some money⟩
def run (f := supply) (d := record goods) (v := amount) := evaluate f endDay d v

theorem ownNonCash :
    lodged .informed goods msg [move] (Failure.plea block) 6 ⟨5,5⟩ endDay = some true ∧
    issue .informed goods msg [move] block endDay (found .no) loss = none ∧
    issue .informed right msg [move] block endDay (found .no) loss = some money ∧
    run supply = answer goods ∧ run cash (record right) (some (cost right)) = answer right := by
  repeat' first | apply And.intro | rfl

theorem possible : Allowed supply endDay (record goods) amount (answer goods) ∧
    ∃ s, Facts supply endDay s ∧ OnRecord supply endDay (record goods) s ∧
      Burden supply endDay (record goods) s ∧ Assessed supply endDay s (cost goods) money := by
  have ok : evaluate supply endDay (record goods) amount = answer goods := ownNonCash.2.2.2.1
  refine ⟨(evaluate_iff ..).mp ok,?_⟩
  have a : award supply endDay (record goods) (some (cost goods)) = some money :=
    congrArg Answer.damages ok
  obtain ⟨s,r,b,x,j,h⟩ := (award_iff ..).mp a
  cases j
  exact ⟨s,r.1,r,b,h⟩

def continuing := {supply with trail := [move,changeOf u]}
def check (l := loss) (d := found .no) (f := continuing) :=
  award f endDay (record goods d) (some (cost goods l))

theorem actor :
    check loss = some money ∧ check {loss with responsibleFor := 7} = none ∧
    check {loss with victim := 3} = none ∧ check {loss with atTime := ⟨5,3⟩} = none ∧
    check loss (found .unknown none) = none ∧ check loss (found .yes) = none ∧
    check loss (found .unknown) = some money ∧
    check loss (found .no) {continuing with box := inbox [sent,{sent with sent := ⟨5,4⟩}]} = none ∧
    (Mail.review goods msg endDay continuing.trail).map (·.current.b.creditor) = some 7 ∧
    run continuing = answer goods := by
  repeat' first | apply And.intro | rfl

def onlyProof := inbox [] .writing [⟨m,2,3,.confirmation,true,⟨5,3⟩⟩]
def byLetter (l : Mail.Letter) := canObject {supply with box := inbox [l]} endDay

theorem notice :
    Mail.clear msg block.whenDue m = false ∧ Mail.seen msg block.whenDue m = true ∧
    Mail.clear onlyProof block.whenDue m = true ∧
    canObject {supply with box := onlyProof} endDay = false ∧
    byLetter sent = true ∧ byLetter {sent with names := 7} = false ∧
    byLetter {sent with addressed := 9} = false ∧ byLetter {sent with fromParty := 9} = false ∧
    byLetter {sent with about := u} = false ∧ byLetter {sent with reached := none} = false ∧
    byLetter {sent with reached := some ⟨5,4⟩} = false ∧
    byLetter {sent with reached := some ⟨5,5⟩} = false ∧
    byLetter {sent with written := false} = false ∧
    canObject {supply with trail := []} endDay = false ∧
    evaluate supply ⟨4,1⟩ (record goods) amount = ⟨none,false,none,none⟩ ∧
    canObject supply ⟨5,3⟩ = false ∧ canObject supply ⟨5,4⟩ = true := by
  repeat' first | apply And.intro | rfl

def noOwn : Answer := ⟨some (owed goods),false,none,none⟩
def different (p : DefaultTime.Block) := run {supply with event := p}

theorem order :
    different event = answer goods ∧ different {event with creditor := 3} = noOwn ∧
    different {event with debtor := 9} = noOwn ∧ different {event with key := 8} = noOwn ∧
    different {event with deal := 18} = noOwn ∧
    different {event with fromTime := ⟨5,3⟩} = noOwn ∧
    different {event with cured := some ⟨5,5⟩} = noOwn ∧
    different {event with response := .omission .terms false} = noOwn ∧
    different {event with response := .omission .act true} = noOwn ∧
    different {event with response := .ignored} = noOwn ∧
    run {supply with object := .thing 76} = noOwn ∧
    run {supply with act := {block with necessary := false}} = noOwn ∧
    run {supply with act := {block with ready := false}} = noOwn ∧
    run {supply with act := {block with noAlternative := false}} = noOwn := by
  repeat' first | apply And.intro | rfl

def dated (e : Evidence) (t : Moment) : Cooperate.Defence :=
  {found e none with personal := ⟨t,e⟩}
def proofAt (d : Cooperate.Defence) := run supply (record goods d)
def noSum (k : Evidence) : Answer := ⟨some (owed goods),true,some (6,2,k),none⟩
theorem findings :
    run supply (record goods) none = noSum .yes ∧
    proofAt (found .yes) = noSum .no ∧ proofAt (found .unknown none) = noSum .unknown ∧
    proofAt (found .conflict) = noSum .conflict ∧ proofAt (found .unknown) = answer goods ∧
    proofAt (dated .yes ⟨5,3⟩) = noSum .unknown ∧ proofAt (dated .yes ⟨5,4⟩) = noSum .no ∧
    proofAt (dated .no ⟨5,4⟩) = answer goods ∧
    (proofAt (found .no (some ⟨5,3⟩))).liability = none := by
  repeat' first | apply And.intro | rfl

def alone (l : Loss) := run supply (record goods) (some (cost goods l))
def wrongDate := {topic goods with start := ⟨5,3⟩}
def wrongItem := {topic goods with debt := {owed goods with object := .thing 76}}
def byCause (c : Cooperate.Receiver.Matter) :=
  run supply (record goods) (some {cost goods with cause := c})
def byProof (c : Cooperate.Receiver.Matter) := run supply {record goods with subject := c}
def outOfFile : Answer := ⟨some (owed goods),true,none,none⟩
theorem sameCause :
    alone {loss with linked := false} = noSum .yes ∧ alone {loss with units := 0} = noSum .yes ∧
    alone {loss with id := 7} = noSum .yes ∧ alone {loss with deal := 77} = noSum .yes ∧
    alone {loss with obligation := 17} = noSum .yes ∧
    alone {loss with atTime := ⟨8,1⟩} = noSum .yes ∧
    run supply (record goods) (some {cost goods with valued := ⟨13,0⟩}) = noSum .yes ∧
    byCause wrongDate = noSum .yes ∧ byCause wrongItem = noSum .yes ∧
    byCause {topic goods with id := 53} = noSum .yes ∧
    byProof wrongDate = outOfFile ∧ byProof wrongItem = outOfFile ∧
    byProof {topic goods with id := 53} = outOfFile := by
  repeat' first | apply And.intro | rfl


def offer : Quality.Event :=
  ⟨⟨71,17,⟨5,4⟩,⟨7,2,6,.thing 75,100⟩⟩,1,false⟩
def refused (e : Quality.Event) :=
  run {supply with event := {event with response := .refusal e true},places := [⟨.term,1⟩]}
theorem refusal :
    refused offer = answer goods ∧ refused {offer with place := 2} = noOwn ∧
    refused {offer with act := {offer.act with what := {offer.act.what with object := .thing 76}}} = noOwn ∧
    refused {offer with act := {offer.act with what := {offer.act.what with recipient := 3}}} = noOwn ∧
    refused {offer with act := {offer.act with what := {offer.act.what with units := 99}}} = noOwn := by
  repeat' first | apply And.intro | rfl

def afterPart (n : Nat) :=
  let given : Item Mail.Action := ⟨72,17,⟨5,2⟩,.pay ⟨7,2,6,.thing 75,n⟩⟩
  {supply with trail := [move,given]}
def rest (n : Nat) := {owed goods with units := n}
def left60 := {topic goods with debt := rest 60}
theorem remaining :
    run (afterPart 40) = ⟨some (rest 60),true,none,none⟩ ∧
    run (afterPart 40) ⟨left60,found .no⟩ (some ⟨left60,loss,⟨7,1⟩⟩) =
      ⟨some (rest 60),true,some (6,2,.yes),some money⟩ ∧
    run (afterPart 100) = ⟨some (rest 0),false,none,none⟩ := by
  repeat' first | apply And.intro | rfl



def dueCare : Fault.Finding := ⟨⟨5,4⟩,.yes⟩
def owner : Cooperate.Receiver.Statement :=
  ⟨topic goods,6,.fault,⟨dueCare,dueCare⟩,none⟩
def records : Cooperate.Receiver.File :=
  ⟨topic goods,owner,[],some ⟨6,2⟩,some ⟨9,1⟩⟩
def withAgent (w : Moment) : Cooperate.Receiver.File :=
  let a := {owner with who := 81,acts := ⟨dueCare,⟨w,.yes⟩⟩}
  {records with roster := [⟨81,6,⟨5,2⟩,none,.mandate,a⟩]}
def raw (x : Cooperate.Receiver.File) :=
  (fromEvidence supply endDay x).map fun d => run supply d
theorem measures :
    raw records = some (noSum .no) ∧
    raw {records with owner := {owner with acts := ⟨dueCare,⟨⟨5,4⟩,.no⟩⟩}} = some (answer goods) ∧
    raw {records with owner := {owner with who := 3}} = none ∧
    raw {records with owner := {owner with subject := wrongDate}} = none ∧
    raw (withAgent ⟨5,3⟩) = some (answer goods) ∧
    raw (withAgent ⟨5,4⟩) = some (noSum .no) ∧
    raw (withAgent ⟨9,2⟩) = some (answer goods) := by
  repeat' first | apply And.intro | rfl



def legacy (f : File) :=
  (lodged .informed f.initial f.box f.trail (Failure.plea f.act) 6 ⟨5,5⟩ endDay,
   issue .informed f.initial f.box f.trail f.act endDay (found .no) loss)

theorem cannotInferActor :
    ¬ ∃ g : (Option Bool × Option Bond) → Option Bond,
      ∀ p, g (legacy {supply with event := p}) = (different p).damages := by
  rintro ⟨g,h⟩
  have a : g (legacy supply) = some money := h event
  have b : g (legacy supply) = none := h {event with creditor := 3}
  cases a.symm.trans b


def oldPlea : Plea := ⟨7,2,3,⟨4,1⟩,⟨4,2⟩,⟨4,2⟩,true⟩
def oldEvent := {supply with
  event := {event with creditor := 3,fromTime := oldPlea.arisen}
  act := {block with whenDue := oldPlea.arisen}}
theorem retained :
    Defence.file .notified .held goods msg [move] oldPlea 6 ⟨5,5⟩ endDay = some true ∧
    lodged .informed goods msg [move] oldPlea 6 ⟨5,5⟩ endDay = some false ∧
    run oldEvent = ⟨some goods.b,false,none,none⟩ := by
  repeat' first | apply And.intro | rfl


def simultaneous := inbox [letter m 6 5 4]
theorem boundary :
    issue .informed right simultaneous [move] block endDay (found .no) loss = some money ∧
    canObject {cash with box := simultaneous} endDay = false ∧
    award {cash with box := simultaneous} endDay (record right) (some (cost right)) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.OwnDelivery.Tests
