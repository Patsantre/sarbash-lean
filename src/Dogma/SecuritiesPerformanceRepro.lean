import Dogma.SecurityInKindSeries
import Dogma.TenderDeposit



set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

namespace Dogma.Goods34
open Dogma Dogma.Cession Dogma.SecurityInKind




def boxes : Object := .thing 84
def cash : Object := .money 2
def shares : Object := .right 72
def due : Moment := ⟨5,1⟩
def cut : Moment := ⟨7,3⟩
def terms : Replacement.Attributes := ⟨due,some 46,some 45⟩
def claimOf (o : Object) (n : Nat) (k : Person := 33) : Right :=
  ⟨⟨15,29,24,.agreement,22,k,.doAct,o,n⟩,.ordinary,terms⟩
def instrument : Personal.Instrument :=
  {id:=31,debtor:=22,creditor:=33,surety:=66,formation:=.writtenAgreement,
   effectiveFrom:=2,scope:=.specified 15,totalPaymentLimit:=none}
def pledge (who := 66) : Deed := .lien ⟨31,15,who⟩ .yes ⟨2,0⟩ ⟨9,3⟩
def doc (p : Bool) (o : Object) (cap := 6) : Cover :=
  ⟨if p then pledge else .surety instrument .inKind,(claimOf o 13).b,o,cap,{divisible:=true}⟩
def mode (p : Bool) := if p then Reading.direct else Reading.material
def proofOfReceipt (id day : Nat) (q : Evidence := .yes) : Item Accepted.Decision :=
  ⟨id+1,29,⟨day,2⟩,⟨33,15,id,q⟩⟩
def act (p : Bool) (o : Object) (n : Nat) (id := 81) (day := 7) : Act :=
  ⟨⟨31,29,15,22,33,66,⟨day,2⟩⟩,
   ⟨31,⟨id,29,⟨day,1⟩,⟨15,66,33,o,n⟩⟩,n⟩,⟨day-1,1⟩,
   .accepted (proofOfReceipt id day) n,
   ⟨id,31,22,if p then .pledger else .surety,if p then .yes else .unknown⟩,
   .yes,.yes,some ⟨day,3⟩⟩
def whole (p : Bool) (o : Object) :=
  assess (mode p) (doc p o 13) (claimOf o 13) 0 (act p o 13) cut

theorem excludedRight (v : Reading) (c : Cover) (r : Right) (used : Nat)
    (x : Act) (t : Moment) (key : Key) (h : r.b.object = .right key) :
    assess v c r used x t = none := by
  apply (refused_iff ..).mpr
  intro ok
  have f := ok.2.1
  cases v <;> simp [Form,h] at f

theorem completeSecurities (p : Bool) :
    let c := doc p shares 13
    let r := claimOf shares 13
    let x := act p shares 13
    Deposit.asset r.b (some 72) = .securities ∧
    base c r x cut = true ∧ received x = true ∧ live r x c.deed = true ∧
    route (mode p) x c.cap c.deed = true ∧ unchanged c.limits r 13 = true ∧
    c.unit = r.b.object ∧ x.conforming = .yes ∧ x.purpose.debtor = r.b.debtor ∧
    x.purpose.event = x.raw.delivery.uid ∧ x.purpose.instrument = c.deed.key ∧
    c.deed.key = x.move.id ∧ c.deed.key ≠ r.b.key ∧
    r.b.units = c.secured.units ∧ x.raw.attributed = r.b.units ∧ c.cap = x.raw.attributed ∧
    form (mode p) r.b.object = false ∧ whole p shares = none ∧
    change r (entry c x) cut true = none ∧
    (whole p boxes).map Award.share = some ⟨claimOf boxes 0,claimOf boxes 13 66,31,⟨7,2⟩⟩ := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl | decide
end Dogma.Goods34
