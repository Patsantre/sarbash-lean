import Dogma.WindupOrder
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace Dogma.Windup.Order.Tests
open Windup.Tests (enough transfer)
open Mortal.Tests (loan)
def next (n := 4) (id := 3) (t := Moment.mk 7 2) : Book :=
  ⟨{loan 4 with key:=9,creditor:=4},enough.entry,[⟨id,17,t,⟨9,2,4,.money 1,n⟩⟩]⟩
def file (d : Moment) (q := next 4) : Estate :=
  ⟨enough.entry,1,[enough,q],
    {transfer 7 with transfer:={(transfer 7).transfer with time:=d},cash:=18},.yes⟩
def yes := file ⟨7,3⟩

theorem later :
    ready yes=true ∧ ready {yes with claims:=yes.claims.reverse}=true ∧
    ready (file ⟨7,1⟩)=false ∧ ready (file ⟨7,2⟩)=false ∧
    ready (file ⟨7,3⟩ (next 3))=false ∧ ready (file ⟨7,3⟩ (next 5))=false ∧
    ready (file ⟨7,3⟩ (next 4 1))=false ∧ ready (file ⟨7,3⟩ (next 4 2))=false ∧
    ready (file ⟨7,3⟩ (next 4 3 ⟨4,0⟩))=false ∧
    ready {yes with claims:=[enough]}=false ∧ ready {yes with claims:=[enough,enough]}=false ∧
    ready {yes with complete:=.unknown}=false ∧
    ready {yes with property:={yes.property with cash:=17}}=false ∧
    ready {yes with property:={yes.property with shareholders:=[5]}}=false ∧
    ready {yes with unit:=2}=false ∧
    ready (file ⟨7,3⟩ {next 4 with entry:={enough.entry with id:=60}})=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Order.Tests
