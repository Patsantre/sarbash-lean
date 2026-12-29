import Dogma.RenewalPersons
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
namespace Dogma.Renewal.Persons.Tests
open Security.Statement (History)
def old (n : Nat) : Terms := ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,n⟩,.loan,⟨4,0⟩⟩
def fresh (d c : Person) : Terms :=
  ⟨{(old 1).b with key:=8,object:=.work 35,debtor:=d,creditor:=c},.labour,⟨12,0⟩⟩
def date : Moment := ⟨5,0⟩
def sign (a b : Terms) : Pact :=
  ⟨a,b,date,⟨a.b.debtor,a,b,date,true,true,⟨4,5⟩⟩,
    ⟨a.b.creditor,a,b,date,true,true,date⟩,true,true,false,false⟩
def change (d c : Person) := sign (old 90) (fresh d c)
def same := change 2 3
def reverse := change 3 2
def invoice : History := ⟨old 90,[],.yes⟩
def keys (v : Identity) (p : Pact) (h := invoice) :=
  (balance h v .strict p date).map (fun a => (a.b.key,a.b.debtor,a.b.creditor))
def paid (n : Nat) : History :=
  ⟨old 100,[⟨48,17,⟨4,1⟩,⟨7,2,3,.money 1,n⟩⟩],.yes⟩

theorem direction :
    keys .sameRoles same=some (8,2,3) ∧ keys .samePeople same=some (8,2,3) ∧
    keys .sameRoles reverse=some (7,2,3) ∧ keys .samePeople reverse=some (8,3,2) ∧
    keys .samePeople (change 3 4)=some (7,2,3) ∧
    keys .samePeople {reverse with barred:=true}=some (7,2,3) ∧
    keys .samePeople {reverse with unsuitable:=true}=some (7,2,3) ∧
    keys .samePeople {reverse with fromCreditor:=same.fromCreditor}=some (7,2,3) ∧
    keys .samePeople reverse (paid 10)=some (8,3,2) ∧
    keys .samePeople reverse (paid 11)=none ∧ keys .samePeople reverse (paid 100)=none ∧
    keys .samePeople reverse {invoice with closed:=.unknown}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Persons.Tests
