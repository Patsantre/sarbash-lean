import Dogma.SecondaryOwner
import Dogma.SecondaryReturnTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Secondary.Special.Assets.Tests
open Secondary.Trials (due call reply cut last basic)
open Triangle.Tests (cash)

def entry (n j : Nat) (x : Evidence := .yes) : Entry := ⟨j,2,1,cut,n,x⟩
def excluded := entry 200 68 .no
def one (u : Evidence) := entry 1 67 u
def file (es : List Entry) : Question :=
  ⟨{basic 100 with basis:=.statute},due,⟨call,some (reply 100 (some last))⟩,[],
    cut,⟨2,.institution,3,cut,1,es,.yes⟩,.yes⟩
def q := file [entry 99 66,excluded]
def read (n : Nat) (e : Evidence) := assess .refusal (file [entry n 66,one e,excluded])

theorem limits :
    assess .refusal q=some .yes ∧ assess .refusal (file [])=some .yes ∧
    read 99 .no=some .yes ∧ read 99 .unknown=some .unknown ∧ read 99 .yes=some .no ∧
    read 100 .unknown=some .no ∧ read 98 .unknown=some .yes ∧ read 98 .conflict=some .conflict ∧
    assess .refusal (file [entry 40 66,entry 59 67])=some .yes ∧
    assess .refusal (file [entry 40 66,entry 60 67])=some .no ∧
    assess .refusal (file [entry 40 66,entry 40 66])=none ∧
    assess .refusal (file [{entry 40 66 with entity:=4}])=none ∧
    assess .refusal (file [{entry 40 66 with unit:=2}])=none ∧
    assess .refusal (file [{entry 40 66 with asOf:=last}])=none := by
  repeat' first | apply And.intro | rfl

def office (r : Register) := assess .refusal {q with estate:=r}
def answer (n : Nat) (when := last) := {q with h:=⟨call,some (reply n (some when))⟩}
def absent := {q with h:=⟨call,none⟩}
def notHim := {reply 100 (some last) with what:={(reply 100 (some last)).what with fromParty:=3}}

theorem direct :
    office {q.estate with kind:=.publicCompany}=some .yes ∧
    office {q.estate with kind:=.other}=none ∧ office {q.estate with owner:=4}=none ∧
    office {q.estate with entity:=4}=none ∧ office {q.estate with verified:=.unknown}=none ∧
    assess .refusal {q with h:=⟨call,some notHim⟩}=none ∧
    assess .refusal {q with complete:=.unknown}=none ∧ assess .refusal (answer 0)=some .no ∧
    assess .refusal (answer 50)=none ∧ assess .refusal (answer 100 ⟨6,4⟩)=some .yes ∧
    assess .refusal (answer 100 cut)=none ∧
    assess .refusal absent=some .no ∧ assess .includingSilence absent=some .yes ∧
    assess .includingSilence (answer 0)=some .no ∧
    assess .includingSilence (answer 0 ⟨6,4⟩)=some .yes := by
  repeat' first | apply And.intro | rfl

def paid (m n : Nat) (t := 3) (j := 72) :=
  assess .refusal {file [entry n 66] with payments:=[cash j 2 m 6 t]}
theorem current :
    paid 40 59=some .yes ∧ paid 40 60=some .no ∧ paid 40 99=some .no ∧
    paid 100 0=some .no ∧ paid 104 0=some .no ∧
    paid 40 59 5=none ∧ paid 40 59 2 3=none ∧ paid 40 59 2 5=none ∧
    assess .refusal {q with payments:=[cash 72 3 40 6 1]}=none ∧
    assess .refusal {q with payments:=[cash 72 2 40 4 2]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Special.Assets.Tests
