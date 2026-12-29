import Dogma.ActualReceipt
import Dogma.SubstituteCases
import Dogma.LoanChecks
set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Tests

open Trials

def prepare (x : Episode) : File :=
  ⟨x.terms,[x.terms],[⟨10,600⟩,⟨20,600⟩],
    ⟨x.sending,x.forAgreement,{x.sending with time:=⟨12,4⟩}⟩,true⟩
def f := prepare thing
def answer (q : File) := read a q sameDay
def change (x : Object) :=
  prepare {thing with terms:={t with asset:=x},sending:={thing.sending with
    what:={thing.sending.what with object:=x}}}

theorem timing :
    read a f ⟨12,2⟩=some false ∧ read a f ⟨12,3⟩=some false ∧
    answer f=some true ∧ answer {f with domestic:=false}=some true ∧
    answer {f with trace:={f.trace with agreement:=601}}=some false ∧
    answer {f with trace:={f.trace with receipt:={f.trace.receipt with uid:=11}}}=none ∧
    answer {f with trace:={f.trace with receipt:={f.trace.receipt with time:=⟨12,1⟩}}}=none ∧
    answer {f with library:=[cash.terms]}=none ∧
    answer {f with votes:=[⟨10,600⟩,⟨20,601⟩]}=none ∧
    answer (prepare {thing with sending:={thing.sending with
      what:={thing.sending.what with recipient:=21}}})=some false ∧
    answer (change (.right 3))=none ∧ answer (prepare cash)=some true ∧
    balanceAt a {cash with terms:={cash.terms with intent:=.ordinary}} sameDay=60 ∧
    ledger [a,b] (episode f) ⟨12,3⟩=[a,b] ∧ ledger [a,b] (episode f) sameDay=[b] := by
  repeat' first | apply And.intro | rfl

def loan : File := prepare {thing with
  terms:={t with debt:=8,atTime:=sameDay}, sending:=⟨14,7,sameDay,⟨8,10,20,.thing 7,1⟩⟩}

theorem insteadOfMoney :
    Bilateral.History.atIssue .exactAmount Bilateral.History.Trial.start ⟨1,1⟩=
      some Bilateral.primary ∧
    Bilateral.primary.direct loan.trace.receipt=false ∧
    read Bilateral.primary loan ⟨12,3⟩=some false ∧
    read Bilateral.primary loan sameDay=some true ∧
    ledger [a,Bilateral.primary] (episode loan) sameDay=[a] := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Receipt.Tests
