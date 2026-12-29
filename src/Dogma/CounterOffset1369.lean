import Dogma.CounterCases1355
import Dogma.OffsetIsolationTests

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 46000

namespace Dogma.Offset.Register.Audit.Catalog.LinkedQuestion
open Trial (a b c act lot debt source several received sent answered no full mistake)
open CounterCases (point deadline earlier fresh reg history insertion supplemented accounts
  balances16 exhausted37 viewAt sentRule)
def totals (s : Source) (es : List Event) (j := 3) (p : Policy := {}) (ns := accounts) :=
  History.balances s p .either es (point j) ns
def need (ids : List Key) : Except Fault (List Report) := .error (.earlyData ids)
def noBars := (false,false)
def withBan := (false,true)
def rightB := {b with term := deadline 3}
def dueC := {c with term := .on ⟨6,0⟩,permittedEarly := true}
def now32 := act a rightB 11 32
def freshDoc (u : Claim) := CounterCases.post (act u rightB 16 33) 3
def branch (k : Nat) : Bar := {agreement := .unknown,onClaim := some (k,7)}


def termsB (x : Bool) : Early.Setting := ⟨rightB.b,true,true,[⟨7,.terms,x⟩],false⟩
def passiveB (ans : Option Bool) := {lot rightB with setting := ans.map termsB}



def openSize : Policy := {volume := .partialOpen}
def early33 := CounterCases.post (act dueC rightB 25 33) 2
def linked (k : Nat) (ans : Option Bool) : Source :=
  let x := ans.getD false
  let bEntry := passiveB ans
  {several (toggle now32 x) (toggle early33 x) with
    entries := [lot a,bEntry,lot dueC true], bar := branch k}
def link45 := received now32 45 0
def link46 := received now32 46 1
def link47 := received early33 47 2 133
def linkedTape := [link45,link46,link47]
def triple := accounts ++ [(203,7)]
def linkRun (k : Nat) (ans : Option Bool) := totals (linked k ans) linkedTape 2 openSize triple
def tripleRow (x : Bool × Bool) (j : Nat) : Report :=
  (x,some (none,[some (0,0,43),some (0,j,37-j),some (0,j,25-j)]))
def wait45 : Report := (noBars,some (some (45,.recorded .unresolved),[none,none,none]))
def reach47 (k : Nat) (ans : Option Bool) (x : Bool × Bool) :=
  (History.past (linked k ans) openSize .either x linkedTape link47).failure
def check47 (k : Nat) (ans : Option Bool) (x : Bool × Bool) :=
  History.possible (linked k ans) openSize .either x linkedTape link47
    ⟨33,early33.d.notice.what⟩ (toggle early33 (ans.getD false))




theorem linkedFork :
    Maturity.Checked (linked 202 none) linkedTape (point 2) ∧
    History.worlds (linked 202 none) = [noBars,withBan] ∧
    linkRun 202 none = need [45,47] ∧ reach47 202 none noBars = none ∧
    check47 202 none noBars = true ∧ check47 202 none withBan = false ∧
    reach47 202 (some true) noBars = some (45,.recorded .unresolved) ∧
    reach47 202 (some true) withBan = none ∧
    check47 202 (some true) noBars = false ∧ check47 202 (some true) withBan = false ∧
    linkRun 202 (some false) = .ok [tripleRow noBars 0,tripleRow withBan 0] ∧
    linkRun 202 (some true) = .ok [wait45,tripleRow withBan 0] ∧
    linkRun 201 none = need [45,47] ∧ check47 201 (some true) withBan = true ∧
    linkRun 201 (some false) = .ok [tripleRow noBars 0,tripleRow withBan 0] ∧
    linkRun 201 (some true) = .ok [wait45,tripleRow withBan 25] := by
  unfold Maturity.Checked
  repeat' first | apply And.intro | rfl




theorem noConsistentYes :
    (∃ ids, History.review (linked 202 none) openSize .either linkedTape (point 2) =
      .error (.earlyData ids) ∧ 47 ∈ ids) ∧
    (∀ x ∈ History.worlds (linked 202 (some true)), check47 202 (some true) x = false) ∧
    ready (toggle early33 false).d.passive (point 2) = false ∧
    (linked 202 none).sheets 132 = (linked 202 (some true)).sheets 132 ∧
    (linked 202 none).sheets 133 = (linked 202 (some true)).sheets 133 := by
  refine ⟨⟨[45,47],rfl,by decide⟩,?_,rfl,rfl,rfl⟩
  intro x hx
  change x ∈ [noBars,withBan] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · rfl
  · rfl

end Dogma.Offset.Register.Audit.Catalog.LinkedQuestion
