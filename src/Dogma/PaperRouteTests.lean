import Dogma.PaperRouteLoss
import Dogma.PaperRouteReplay

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Dogma.Personal.PaperRoute.Tests
open LaterPapers (Way)
open Papers.Listing (Sheet)
open PaperCure.Tests (t first last doc)

def payments : Pair :=
  let f := Transfer.credit 20
  ⟨⟨f.i,f.primary.b,f.primary.terms,.yes,.yes,.literal,[]⟩,
    ⟨f.i.id,f.paid.delivery⟩,⟨t 0 0,[],Replay.receipt80.paid.delivery,t 7 0,.yes,.yes⟩,.yes⟩

def title : Title :=
  ⟨(Transfer.credit 20).paid,⟨0,{loan 7 80 with creditor := 2},payments.cover.terms,t 2 2⟩⟩

def own := doc 3 (.surety 100)
def mail : Agreement :=
  ⟨⟨100,(1,2),.separate 201,t 2 0,t 4 0,some 3,.yes⟩,.courier,[.registered]⟩
def inside := {mail with pact := {mail.pact with form := .ownText}}

def parcel (w : Way) (bad : List Key := []) : Parcel :=
  ⟨⟨7,⟨48,11,t 3 2,⟨1,2,100,6,[first,last]⟩⟩⟩,5,100,w,bad⟩
def file (w : Way) (bad : List Key := []) (a := some mail) : File :=
  ⟨payments,.exposition,⟨[first,last,own],.yes⟩,[parcel w bad],.yes,t 4 0,a⟩
def atLoss := t 5 1
def listed (x : File) (u := atLoss) := inspect x u
def remaining (x : File) (u := atLoss) := (listed x u).bind Prod.snd
def broken := file .registered [2]
def bare := {broken with agreement := none}

theorem acquired :
    acquire payments = some title ∧ title.prior.attributed = 20 ∧
    title.last.successor.units = 80 ∧ title.units = 100 ∧ title.last.held = 0 ∧
    title.prior.delivery.uid = 5 ∧ payments.second.actual.uid = 6 ∧
    DocumentPortion.transfer payments.entry = some ([title.prior],title.last) := by
  repeat' first | apply And.intro | rfl

theorem routes :
    listed (file .courier) = some (title,some []) ∧
    listed (file .registered) = some (title,some []) ∧
    listed (file .personal) = some (title,some [first,last]) ∧
    listed (file .personal [] none) = some (title,some []) ∧
    listed (file .courier [] (some inside)) = some (title,some []) ∧
    listed (file .registered [] (some inside)) = some (title,some []) ∧
    listed (file .personal [] (some inside)) = some (title,some [first,last]) ∧
    limit (file .personal) = limit (file .personal [] none) ∧
    (parcel .personal).act = (parcel .registered).act ∧
    (parcel .courier).act = (parcel .registered).act := by
  repeat' first | apply And.intro | rfl

theorem readings :
    remaining broken = some [last] ∧
    remaining {broken with view := .quotation} = some [] ∧
    remaining {broken with view := .printed} = some [own] ∧
    remaining {broken with events := []} = some [first,last] ∧
    remaining {broken with events := [],view := .printed} = some [own] ∧
    remaining {broken with events := [],view := .quotation} = some [first] ∧
    listed {broken with recorded := .unknown} = some (title,none) ∧
    listed {broken with inventory := ⟨[first,last],.unknown⟩} = some (title,none) := by
  repeat' first | apply And.intro | rfl

theorem concreteFacts :
    Acquired payments title ∧ Facts broken title atLoss ∧
    Missing broken title atLoss last ∧ Handed broken title atLoss first := by
  obtain ⟨h,f,r⟩ := (inspect_iff broken atLoss title [last]).mp rfl
  refine ⟨h,f,?_,(handed_iff ..).mp rfl⟩
  apply (pending_iff ..).mp
  rw [(remainder_iff ..).mpr r]
  exact List.mem_cons_self ..

def changePacket (p : Parcel) (a : Papers.Listing.Bundle.Packet) :=
  {p with act := {p.act with packet := a}}
def alone (p : Parcel) := {broken with events := [p]}
def goodBox := parcel .courier
def box := goodBox.packet
def packed (s : Sheet) := alone (changePacket goodBox
  {box with what := {box.what with contents := [first,s]}})

theorem substitutions :
    remaining (packed first) = some [last] ∧
    remaining (packed {last with edition := 2}) = some [last] ∧
    remaining (packed {last with debt := loan 7 80}) = some [last] ∧
    remaining (alone {goodBox with extent := 80}) = some [first,last] ∧
    remaining (alone {goodBox with earlierReceipt := 6}) = some [first,last] ∧
    remaining (alone (changePacket goodBox {box with what := {box.what with receipt := 5}})) =
      some [first,last] ∧
    remaining (alone (changePacket goodBox {box with what := {box.what with recipient := 0}})) =
      some [first,last] ∧
    remaining (alone (changePacket goodBox {box with time := t 2 2})) = some [first,last] ∧
    remaining (alone (changePacket goodBox {box with time := t 2 3})) = some [] ∧
    listed (alone (changePacket goodBox {box with uid := 5})) = some (title,none) ∧
    listed {broken with events := [goodBox,parcel .personal]} = some (title,none) := by
  repeat' first | apply And.intro | rfl

def amended (p : Papers.Listing.Delay.Pact) :=
  {broken with agreement := some {mail with pact := p}}
def smaller := {payments with second := {payments.second with
    actual := {payments.second.actual with what := {payments.second.actual.what with units := 79}}}}
def otherDebt := {payments.first.cash with what := {payments.first.cash.what with forKey := 8}}

theorem altered :
    listed (amended {mail.pact with parties := (0,2)}) = some (title,none) ∧
    listed (amended {mail.pact with effective := .unknown}) = some (title,none) ∧
    listed (amended {mail.pact with id := 101}) = some (title,none) ∧
    listed (amended {mail.pact with form := .separate 100}) = some (title,none) ∧
    acquire {payments with first := ⟨100,otherDebt⟩} = none ∧
    acquire {payments with first := ⟨100,{payments.first.cash with uid := 6}⟩} = none ∧
    acquire {payments with complete := .unknown} = none ∧
    (acquire smaller).map Title.units = some 99 ∧
    remaining {file .courier with funds := smaller} = some [first,last] ∧
    remaining {alone {goodBox with extent := 99} with funds := smaller} = some [] := by
  repeat' first | apply And.intro | rfl

def request : Request := ⟨⟨100,2,1,atLoss,[2],9,0,.yes⟩,79,80,[],.yes,9⟩
def forPapers (ks : List Key) := {request with episode := {request.episode with papers := ks}}
def linked (v : Evidence) := {request with episode := {request.episode with related := v}}
def cured (u : Moment) :=
  {bare with events := bare.events ++ [changePacket goodBox {box with uid := 49,time := u}]}

def byCash := Mode.offset .received
def byDebt := Mode.offset .accrued
def cap (x : File) (q := request) (s := LaterPapers.Silence.unresolved)
    (m := byCash) (u := 0) :=
  (room x q s m u).map fun r => (r.2.1.basis,r.2.1.fee,r.2.2)

theorem namedOnly :
    cap bare = some (.withoutPact,0,9) ∧ cap bare (forPapers [1]) = some (.withoutPact,0,0) ∧
    cap bare (forPapers [1,2]) = some (.withoutPact,0,9) ∧
    cap bare (forPapers [2,2]) = none ∧ cap bare (forPapers [3]) = none ∧
    cap (file .registered [1] none) = some (.withoutPact,0,0) ∧
    cap (file .registered [1,2] none) (forPapers [1,2]) = some (.withoutPact,0,9) ∧
    cap bare (linked .unknown) = none ∧ cap bare (linked .no) = some (.withoutPact,0,0) ∧
    cap bare {request with episode := {request.episode with claimant := 0}} = none ∧
    cap bare {request with asked := 4} = some (.withoutPact,0,4) ∧
    cap bare {request with episode := {request.episode with covered := 3}} =
      some (.withoutPact,0,6) ∧
    possible bare request .unresolved byCash 0 0 = some true ∧
    possible bare request .unresolved byCash 0 9 = some true ∧
    possible bare request .unresolved byCash 0 10 = some false := by
  repeat' first | apply And.intro | rfl

theorem ordinaryWitness :
    Acquired payments title ∧ Facts bare title atLoss ∧ Known bare title request ∧
      Breach bare title request.episode := by
  have k := (ordinary_iff bare request .unresolved byCash 9 rfl (by decide)).mp rfl
  obtain ⟨⟨z,a,r⟩,_⟩ := k
  have eq := Option.some.inj (((acquire_iff ..).mpr a).symm.trans acquired.1)
  subst z
  exact ⟨a,r⟩

theorem time :
    cap bare {request with episode := {request.episode with atTime := t 4 0}} =
      some (.withoutPact,0,0) ∧
    cap bare {request with episode := {request.episode with atTime := t 4 1}} =
      some (.withoutPact,0,9) ∧
    cap (cured (t 5 1)) = some (.withoutPact,0,0) ∧
    cap (cured (t 5 2)) = some (.withoutPact,0,9) ∧
    remaining (cured (t 5 1)) (t 7 0) = some [] ∧
    remaining (cured (t 5 2)) (t 7 0) = some [] ∧
    sanction broken (t 4 0) = some (title,0) ∧
    sanction broken (t 4 1) = some (title,3) ∧
    sanction (amended {mail.pact with limit := t 5 1}) atLoss = some (title,0) := by
  repeat' first | apply And.intro | rfl

theorem methods :
    sanction (file .courier) atLoss = some (title,0) ∧
    sanction (file .registered) atLoss = some (title,0) ∧
    sanction (file .personal) atLoss = some (title,3) ∧
    sanction (file .personal [] none) atLoss = some (title,0) ∧
    sanction (file .personal [] (some inside)) atLoss = some (title,3) ∧
    sanction broken atLoss = some (title,3) ∧
    cap broken = none ∧ cap broken (linked .unknown) .retainLoss = none ∧
    cap broken (linked .no) .retainLoss = some (.supplementary,3,0) ∧
    cap broken (forPapers [1]) .retainLoss = some (.supplementary,3,0) ∧
    cap broken request .retainLoss = some (.supplementary,3,9) ∧
    cap broken request .retainLoss byDebt = some (.supplementary,3,6) := by
  repeat' first | apply And.intro | rfl



def pay (i k n : Nat) : Item Delivery := ⟨60+i,11,t 6 i,⟨k,1,2,.money 1,n⟩⟩
def fee3 := pay 1 80 3
def loss6 := pay 2 79 6
def afterFee := {request with payments := [fee3]}
def settled := {request with payments := [fee3,loss6]}
def left (q : Request) (m := byCash) := cap broken q .retainLoss m
def allows (q : Request) (u n : Nat) := possible broken q .retainLoss byCash u n

theorem feeAlone :
    feeBalance broken request = some (title,3,3) ∧
    feeBalance broken {request with payments := [pay 1 80 1]} = some (title,3,2) ∧
    feeBalance broken afterFee = some (title,3,0) ∧
    feeBalance broken {linked .unknown with payments := [fee3]} = some (title,3,0) ∧
    feeBalance broken {request with payments := [pay 1 81 3]} = some (title,3,3) ∧
    feeBalance broken {request with payments := [fee3,pay 2 80 1]} = none ∧
    feeBalance bare request = some (title,0,0) ∧
    feeBalance bare afterFee = none := by
  repeat' first | apply And.intro | rfl

theorem separateMoney :
    left request = some (.supplementary,3,9) ∧
    left {request with payments := [pay 1 80 1]} = some (.supplementary,3,8) ∧
    left {request with payments := [pay 1 80 1]} byDebt = some (.supplementary,3,6) ∧
    left afterFee = some (.supplementary,3,6) ∧
    left afterFee byDebt = some (.supplementary,3,6) ∧
    left afterFee .cumulative = some (.supplementary,3,9) ∧
    left {request with payments := [pay 1 81 3]} = some (.supplementary,3,9) ∧
    left {request with payments := [fee3,pay 2 79 4]} = some (.supplementary,3,2) ∧
    left settled = some (.supplementary,3,0) ∧
    left {settled with episode := {settled.episode with papers := [1,2]}} =
      some (.supplementary,3,0) ∧
    allows request 3 6 = some true ∧ allows request 3 7 = some false ∧
    allows afterFee 0 6 = some true ∧ allows afterFee 0 9 = some false ∧
    allows settled 0 1 = some false ∧ allows afterFee 3 0 = none := by
  repeat' first | apply And.intro | rfl

theorem attempts :
    left {request with payments := [fee3,fee3]} = none ∧
    left {request with payments := [fee3,pay 2 80 3]} = none ∧
    left {request with payments := [fee3,pay 2 79 7]} = none ∧
    left {request with payments := [{fee3 with uid := 48}]} = none ∧
    left {request with payments := [{fee3 with time := t 5 0}]} = none ∧
    left {request with payments := [{fee3 with what := {fee3.what with giver := 0}}]} = none ∧
    left {afterFee with lossKey := 80} = none ∧
    left {afterFee with recorded := .unknown} = none ∧
    cap bare {request with payments := [pay 1 79 9]} = some (.withoutPact,0,0) ∧
    cap (amended {mail.pact with fixed := some 12})
      {request with payments := [pay 1 80 12]} .retainLoss = some (.supplementary,12,0) ∧
    cap (amended {mail.pact with fixed := some 12})
      {request with payments := [pay 1 80 3]} .retainLoss = some (.supplementary,12,6) := by
  repeat' first | apply And.intro | rfl



theorem notOneTerm :
    ¬ ∃ a, ∀ w, Replay.fitsWay a w = accepts (some mail) (t 5 0) w := by
  rintro ⟨a,h⟩
  have b := Replay.b1213_twoWays a
  rw [h,h,h] at b
  have c : false = true := b rfl rfl
  cases c

theorem notOneReceipt (x : LaterPapers.Input) (d : LaterPapers.Duty)
    (ok : LaterPapers.arise x.b = some d)
    (one : x.b.payment.paid.delivery.what.units = 20 ∨
      x.b.payment.paid.delivery.what.units = 80) :
    d.right.successor.units ≠ title.units :=
  Nat.ne_of_lt (Replay.b1214_bound x d ok one)

theorem financialWitness :
    Assessed broken afterFee .retainLoss title ⟨.supplementary,3,9⟩ ∧
    Ceiling afterFee byCash ⟨.supplementary,3,9⟩ 0 6 :=
  (room_iff ..).mp rfl

theorem exactChoices (u n : Nat) :
    allows afterFee u n = some true ↔ u = 0 ∧ n ≤ 6 := by
  have h : quote broken afterFee .retainLoss = some (title,⟨.supplementary,3,9⟩) :=
    (quote_iff ..).mpr financialWitness.1
  rw [allows,possible_iff]
  have criterion :
      (∃ z b, Assessed broken afterFee .retainLoss z b ∧ Within afterFee byCash b u n) ↔
      Within afterFee byCash ⟨.supplementary,3,9⟩ u n := by
    constructor
    · rintro ⟨z,b,ok,cap⟩
      have eq := Option.some.inj (h.symm.trans ((quote_iff ..).mpr ok))
      cases eq
      exact cap
    · exact fun cap => ⟨_,_,financialWitness.1,cap⟩
  rw [criterion]
  change (3 + u ≤ 3 ∧ n ≤ 9 ∧ min (3 + u) 9 + 0 + n ≤ 9) ↔ _
  omega

end Dogma.Personal.PaperRoute.Tests
