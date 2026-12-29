import Dogma.WindupEstateClosing
import Dogma.WindupCommonTests
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 16000
namespace Dogma.Windup.Pool.Tests
open Order (Estate)
open Windup.Tests (enough paid cut)
open Mortal.Tests (day loan)
open Common.Tests (plan reserve onward)

def next (a : Deal) (n:=4) (id:=3) (k:=9) (payee:=4) (unit:=1) : Book :=
  ⟨{loan 4 with key:=k,creditor:=4,deal:=a},enough.entry,
    [⟨id,a,⟨7,2⟩,⟨k,2,payee,.money unit,n⟩⟩]⟩
def pool (a : Deal) := Order.Tests.file ⟨7,3⟩ (next a)
def mix := pool 18
def alter (q : Book) := {mix with claims:=[enough,q]}
def partialBook : Book := {enough with settled:=[paid 8]}

theorem firstCase :
    Order.ready (pool 17)=true ∧ Order.ready mix=false ∧ ready mix=true ∧
    ready {mix with claims:=mix.claims.reverse}=true ∧
    Order.given mix.claims=14 ∧ mix.property.cash=18 ∧ mix.property.transfer.what.units=4 ∧
    ready (alter (next 18 4 3 7))=true ∧ ready (alter (next 17 4 3 7))=false ∧
    ready (alter {next 18 with settled:=(next 17).settled})=false ∧
    ready (alter {next 18 with entry:={enough.entry with id:=56}})=false ∧
    ready (alter (next 18 4 3 9 5))=false ∧ ready (alter (next 18 4 3 9 4 2))=false ∧
    ready (alter (next 18 4 1))=false ∧ ready (alter (next 18 4 2))=false ∧
    ready (alter (next 18 3))=false ∧ ready (alter (next 18 5))=false ∧
    ready {mix with claims:=[partialBook,next 18 6]}=false ∧
    ready {mix with complete:=.unknown}=false ∧
    ready (Order.Tests.file ⟨7,2⟩ (next 18))=false ∧ ready (Order.Tests.file ⟨7,1⟩ (next 18))=false := by
  repeat' first | apply And.intro | rfl

theorem blocked (p : Property) :
    Order.ready {mix with property:=p}=false :=
  differentDeals (q:=enough) (r:=next 18) (by exact List.mem_cons_self ..)
    (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)

def mass (n : Nat) : Estate :=
  {Common.Tests.file n with claims:=mix.claims}
def check (e : Estate) (xs:=[reserve 6,onward]) (x:=0) :=
  (assess e plan xs cut cut x).map fun z =>
    (z.ledger.reserved,z.ledger.used,z.reserveLeft,z.otherLeft)

theorem joint :
    Common.Tests.ask (mass 24)=false ∧ check (mass 24)=some (6,6,0,0) ∧
    check (mass 18)=none ∧ check (mass 23)=none ∧
    check (mass 24) [reserve 6]=some (6,0,6,0) ∧
    check (mass 24) [reserve 5,onward] 1=none ∧
    check (mass 24) [reserve 6 1,onward]=none ∧
    check (mass 24) [reserve 6 41 ⟨7,2⟩,onward]=none ∧
    check (mass 24) [reserve 6 41 ⟨11,1⟩,onward]=none ∧
    check {mass 24 with claims:=[enough,next 17 4 3 80]}=none ∧
    check {mass 24 with claims:=[enough,next 18 4 3 80]}=some (6,6,0,0) ∧
    check {mass 24 with property:={ (mass 24).property with
      transfer:={ (mass 24).property.transfer with deal:=19}}}=some (6,6,0,0) := by
  repeat' first | apply And.intro | rfl

def short := {mass 12 with claims:=[partialBook,next 18]}
theorem distinction :
    closedBook short ⟨12,1⟩ cut .yes=none ∧
    closedBook short ⟨12,2⟩ (day 13) .yes=none ∧
    closedBook short ⟨12,2⟩ (day 14) .yes=some (2,[(17,7,3,2),(18,9,4,0)]) ∧
    closedBook short cut cut .unknown=none ∧ closedBook short cut cut .no=none ∧
    closedBook short cut cut .conflict=none ∧
    ready short=false ∧ writeOff partialBook .debtor cut cut .yes=some 2 ∧
    closedBook mix cut cut .yes=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Pool.Tests
