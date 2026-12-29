import Dogma.TransferTariff
import Dogma.CessionBankStageTests

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Cession.TransferTariff.Tests
open Bank Bank.Price
open Cession.Trials (m)
open Mail.Trials (endDay)
open Bank.Tests (share remit booking tariff assignment)
open Bank.Price.Test (banks menu charge)




def retained (f : Nat) : Pair.Line :=
  ⟨{remit with id:=41, number:=110, amount:=60, ordered:=⟨8,1⟩},
   {booking with id:=42, order:=41, number:=110, amount:=60, booked:=⟨8,2⟩},
   {menu 3 with localFee:=f},
   {tariff with posting:=42, charged:=f, usual:=f}⟩

def assigned (g : Nat) : Pair.Line := ⟨remit,booking,menu g,charge g⟩

def story (f g : Nat) (xs : History := []) : Story :=
  ⟨share,banks,menu 3,retained f,assigned g,false,xs⟩

def refund (id day who n : Nat) : Item Delivery :=
  ⟨id,m.deal,⟨day,1⟩,⟨m.id,who,m.debtor,.money 1,n⟩⟩

def one := refund 53 10 m.old 1
def two := refund 54 11 m.next 2
def part := splitAt share.r m 40

def view (h : Story) (t := endDay) (v := Cost.Reading.paragraph) :=
  (run h v t).map fun z =>
    (z.account,z.ground,z.claim.map fun c => (c.base,c.offset,c.openSum,c.excess))



def small := story 2 1 [one]
def cut : Moment := ⟨9,3⟩

theorem three_instead_of_two :
    transfer small.x cut = some part ∧
    part.prior.b.units = 60 ∧ part.acquired.b.units = 40 ∧
    view small cut = some (⟨0,0,102,103,0,103,1⟩,.usual,some (1,0,1,0)) ∧
    view small one.time = some (⟨0,0,102,103,1,102,0⟩,.usual,some (1,1,0,0)) ∧
    view (story 2 0) = some (⟨0,0,102,102,0,102,0⟩,.usual,some (0,0,0,0)) ∧
    view (story 1 0) = some (⟨0,0,102,101,0,101,0⟩,.usual,some (0,0,0,0)) := by
  repeat' first | apply And.intro | rfl



def both := story 2 3 [one,two]
def ask (t : Moment) (who n : Nat) :=
  (run both .paragraph t).any fun z =>
    z.claim.any fun c => Cost.demand c m.debtor who 1 n

theorem both_paid :
    view both cut = some (⟨0,0,102,105,0,105,3⟩,.usual,some (3,0,3,0)) ∧
    view both one.time = some (⟨0,0,102,105,1,104,2⟩,.usual,some (3,1,2,0)) ∧
    ask one.time 3 2 = true ∧ ask one.time 6 2 = true ∧
    ask one.time 3 3 = false ∧ ask one.time 7 1 = false ∧
    view both two.time = some (⟨0,0,102,105,3,102,0⟩,.usual,some (3,3,0,0)) ∧
    ask two.time 3 1 = false ∧ ask two.time 6 1 = false ∧
    view (story 2 3 [one,refund 54 11 6 3]) =
      some (⟨0,0,102,105,4,101,0⟩,.usual,some (3,3,0,1)) ∧
    view (story 3 3) = some (⟨0,0,102,106,0,106,4⟩,.usual,some (4,0,4,0)) := by
  repeat' first | apply And.intro | rfl

def optional (h : Story) :=
  {h with buyer:={h.buyer with invoice:={h.buyer.invoice with necessary:=false}}}

def org := {small with x:={share with citizen:=false}}
def agreed := {small with x:={share with facts:={approvals:=[⟨m,2,m.date,false⟩]}}}
def special := {small with special:=true}
def unrelated := {small with buyer:={small.buyer with invoice:={charge 1 with caused:=false}}}

theorem grounds :
    view (optional small) cut = some (⟨0,0,102,103,0,103,1⟩,.usual,some (0,0,0,0)) ∧
    view (optional small) cut .proposal = view small cut ∧
    view unrelated cut .proposal = view (optional small) cut ∧
    view org cut = some (⟨0,0,102,103,0,103,1⟩,.outside,none) ∧
    view org cut .proposal = view small cut ∧
    view agreed cut .proposal = view org cut ∧ view agreed cut = view org cut ∧
    view special cut = some (⟨0,0,102,103,0,103,1⟩,.special,none) ∧
    view org one.time = some (⟨0,0,102,103,1,102,0⟩,.outside,none) ∧
    view (optional small) one.time =
      some (⟨0,0,102,103,1,102,0⟩,.usual,some (0,0,0,1)) := by
  repeat' first | apply And.intro | rfl

theorem exceptions :
    transfer {share with facts:={burden:=true,divisible:=false}} cut = some part ∧
    transfer {share with facts:={cashPartBan:=true}} cut = none ∧
    transfer {share with facts:={essential:=true}} cut = none ∧
    transfer (assignment 0) cut = none ∧ transfer (assignment 100) cut = none ∧
    transfer (assignment 101) cut = none ∧
    transfer share ⟨4,1⟩ = none ∧
    view {small with x:={share with facts:={cashPartBan:=true}}} cut = none := by
  repeat' first | apply And.intro | rfl


theorem not_unconditional :
    ¬ ∀ (h : Story) (t : Moment) (z : Report) (c : Cost.Balance),
      run h .paragraph t = some z →
      transfer h.x t = some z.rights →
      z.rights.prior.b.units + z.rights.acquired.b.units = h.x.r.b.units →
      z.account.dueOld = 0 → z.account.dueBuyer = 0 →
      c.base = fees h - single h → z.claim = some c →
      z.account.net ≤ z.account.unsplit := by
  intro all
  have bad : (103 : Int) ≤ 102 :=
    all small cut (report small .paragraph cut part) ⟨1,0,1,0,m,1⟩
      rfl rfl rfl rfl rfl rfl rfl
  omega



theorem closed_but_costly :
    ∃ (h : Story) (t : Moment) (z : Report) (c : Cost.Balance),
      run h .paragraph t = some z ∧ z.claim = some c ∧
      c.base = 1 ∧ c.openSum = 0 ∧ c.excess = 0 ∧
      z.account.paid = 1 ∧ z.account.burden = 3 := by
  let h := optional (story 3 3 [one])
  exact ⟨h,endDay,report h .paragraph endDay part,⟨1,1,0,0,m,1⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def withCredit (p : Posting) :=
  {small with buyer:={small.buyer with credit:=p}}


theorem bad_wires :
    transfer (withCredit {booking with received:=false}).x cut = some part ∧
    view (withCredit {booking with received:=false}) cut = none ∧
    view {small with old:={small.old with credit:={small.old.credit with received:=false}}} = none ∧
    view (withCredit {booking with number:=110}) = none ∧
    view (withCredit {booking with order:=41}) = none ∧
    view (withCredit {booking with unit:=2}) = none ∧
    view (withCredit {booking with fromParty:=3}) = none ∧
    view (withCredit {booking with reference:={m with id:=12}}) = none ∧
    view (withCredit {booking with amount:=39}) = none ∧
    view {small with buyer:={small.buyer with credit:={booking with id:=42}, invoice:={charge 1 with posting:=42}}} = none ∧
    view small ⟨9,1⟩ = none ∧
    view {small with buyer:={small.buyer with tariff:=menu 3}} = none ∧
    view {small with buyer:={small.buyer with invoice:={charge 1 with posting:=42}}} = none ∧
    view {small with whole:={menu 3 with last:=⟨8,1⟩}} = none ∧
    view {small with banks:={banks with client:=7}} = none := by
  repeat' first | apply And.intro | rfl

theorem bad_receipts :
    view (story 2 3 [one,{two with uid:=53}]) = none ∧
    view (story 2 3 [one,{two with uid:=42}]) = none ∧
    view (story 2 3 [one,{two with time:=one.time}]) = none ∧
    view (story 2 3 [two,one]) = none ∧
    view (story 2 3 [{one with time:=booking.booked}]) = none ∧
    view (story 2 3 [{one with time:=m.date}]) = none ∧
    view (story 2 3 [refund 53 10 8 3]) = none ∧
    view (story 2 3 [{one with deal:=19}]) = none ∧
    view (story 2 3 [{one with what:={one.what with forKey:=12}}]) = none ∧
    view (story 2 3 [{one with what:={one.what with recipient:=3}}]) = none ∧
    view (story 2 3 [{one with what:={one.what with object:=.money 2}}]) = none ∧
    view (story 2 3 [refund 53 10 3 0]) = none := by
  repeat' first | apply And.intro | rfl



def flatRate (n : Nat) : Story :=
  let rate := {menu n with localFee:=n}
  let u := story n n
  {u with
    whole:=rate
    old:={u.old with tariff:=rate}
    buyer:={u.buyer with tariff:=rate, invoice:={charge n with usual:=n}}}

theorem tariffs :
    view (flatRate 2) = some (⟨0,0,102,104,0,104,2⟩,.usual,some (2,0,2,0)) ∧
    view (flatRate 3) = some (⟨0,0,103,106,0,106,3⟩,.usual,some (3,0,3,0)) ∧
    view (story 2 2) = view (flatRate 2) ∧
    view (story 2 3) = some (⟨0,0,102,105,0,105,3⟩,.usual,some (3,0,3,0)) ∧
    view (story 1 2) = view small cut ∧
    view (story 2 3 [refund 55 10 6 106]) =
      some (⟨0,0,102,105,106,-1,0⟩,.usual,some (3,3,0,103)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TransferTariff.Tests
