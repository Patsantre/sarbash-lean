import Dogma.CreditSafeguard



set_option autoImplicit false
namespace Dogma.CreditSafeguard.Tests
open Competition Replacement

def tick (n : Nat) : Moment := ⟨10,n⟩
def bids : Market := ⟨17,77,tick 4,[⟨tick 1,45⟩,⟨tick 3,75⟩]⟩
def lot : Cession.Bundle.Satellite := {Book.cover with kind := .collateral}
def exampleFile (f : Facts) (s : Cession.Bundle.Satellite) (l : Limits := {}) : Dossier :=
  ⟨⟨f,.equivalent,.explanation,.originalFirst,l,Book.loan,s,0⟩,
   ⟨f.bond,f.t.due,true,[s]⟩,bids⟩
def standard := exampleFile (initiativePayment 40) lot
def instruction : Order := ⟨9,17,tick 2,⟨30,7,77⟩⟩
def early := some instruction
def later := some {instruction with time := tick 3}
def part : Portion :=
  ⟨20,60,⟨7,17,5,.agreement,10,30,.doAct,.money 1,40⟩,Book.loan⟩

def low : Sale := ⟨45,45,⟨⟨45,0⟩,⟨0,0⟩,⟨15,40⟩⟩⟩
def high : Sale := ⟨75,70,⟨⟨60,10⟩,⟨0,0⟩,⟨0,30⟩⟩⟩
def damage : Report := ⟨part,70,low,high,15,15⟩
def intact : Report := ⟨part,70,high,high,0,0⟩

theorem accelerated : evaluate standard early = some damage := by rfl



theorem sameTransfer :
    evaluate {standard with file := {standard.file with transition := .quotation}} early =
      some damage ∧ evaluate standard early = some damage := ⟨rfl,accelerated⟩

theorem sameHistory :
    evaluate standard none = some intact ∧
    Result standard early damage ∧ Result standard none intact :=
  ⟨replay _ _ _ accelerated,(evaluate_iff ..).mp accelerated,
   (evaluate_iff ..).mp (replay _ _ _ accelerated)⟩

theorem lost46 :
    CanGet standard part 70 none 46 ∧ ¬CanGet standard part 70 early 46 :=
  (lost_iff _ _ _ accelerated 46).mpr (by decide)



theorem harmDespitePriority :
    damage.restricted = true ∧ damage.actual.awards.security.fresh = 0 ∧
    ∀ s, s = damage.actual ∨ s = damage.control →
      s.awards.security ∈ outcomes .originalFirst (rights part) s.pool ∧
      s.awards.security ∈ outcomes .protectsAlone (rights part) s.pool := by
  refine ⟨(restricted_iff _ _ _ accelerated).mpr ⟨instruction,rfl,46,lost46⟩,rfl,?_⟩
  intro s branch
  have facts := priority_both _ _ _ accelerated s branch
  exact ⟨facts.1,facts.2.1⟩


theorem atOpening :
    evaluate standard later = some intact ∧ intact.restricted = false ∧
    ∀ n, CanGet standard part 70 none n → CanGet standard part 70 later n := by
  have h : evaluate standard later = some intact := by rfl
  exact ⟨h,rfl,(unharmed_iff _ _ _ h).mp rfl⟩

def onlySuccessor := {standard with market :=
  {bids with bids := [⟨tick 1,60⟩,⟨tick 3,75⟩]}}
def justEnough : Sale := ⟨60,60,⟨⟨60,0⟩,⟨0,0⟩,⟨0,40⟩⟩⟩

theorem smallerPool :
    evaluate onlySuccessor early = some ⟨part,70,justEnough,high,0,0⟩ ∧
    justEnough.pool < high.pool ∧ justEnough.awards.security.fresh < high.awards.security.fresh ∧
    ∀ n, CanGet onlySuccessor part 70 none n → CanGet onlySuccessor part 70 early n := by
  have h : evaluate onlySuccessor early = some ⟨part,70,justEnough,high,0,0⟩ := by rfl
  exact ⟨h,by decide,by decide,(unharmed_iff _ _ _ h).mp rfl⟩



def tooLate := {standard with market :=
  {bids with bids := [⟨tick 1,45⟩,⟨tick 5,75⟩]}}
def shortage : Report := ⟨part,70,low,low,0,0⟩

theorem shortWithoutHarm :
    evaluate tooLate early = some shortage ∧
    shortage.actual.awards.shortfall.original = 15 ∧ shortage.restricted = false ∧
    ∀ n, CanGet tooLate part 70 none n → CanGet tooLate part 70 early n := by
  have h : evaluate tooLate early = some shortage := by rfl
  exact ⟨h,rfl,rfl,(unharmed_iff _ _ _ h).mp rfl⟩



theorem noStaticTest :
    ¬ ∃ test : Selected.File → Attach.Inventory → Option Order → Portion → Nat → Sale → Bool,
      ∀ d e z, evaluate d e = some z →
        test d.file d.inventory e z.portion z.cap z.actual = z.restricted := by
  rintro ⟨test,ok⟩
  have yes := ok _ _ _ accelerated
  have no := ok _ _ _ shortWithoutHarm.1
  change test standard.file standard.inventory early part 70 low = true at yes
  change test standard.file standard.inventory early part 70 low = false at no
  exact Bool.noConfusion (yes.symm.trans no)



def offset := {standard with file := {standard.file with funds := 15}}
def withCash : Report :=
  ⟨part,70,⟨45,45,⟨⟨45,0⟩,⟨15,0⟩,⟨0,40⟩⟩⟩,
           ⟨75,70,⟨⟨60,10⟩,⟨0,15⟩,⟨0,15⟩⟩⟩,15,0⟩
theorem offsetExactly :
    evaluate offset early = some withCash ∧ withCash.securityLoss = 15 ∧
    ∀ n, CanGet offset part 70 none n → CanGet offset part 70 early n := by
  have h : evaluate offset early = some withCash := by rfl
  exact ⟨h,rfl,(unharmed_iff _ _ _ h).mp rfl⟩


theorem ratioStillDifferent :
    ⟨27,18⟩ ∈ outcomes .ratio (rights part) damage.actual.pool ∧
    ⟨27,18⟩ ∉ outcomes .originalFirst (rights part) damage.actual.pool := by
  simp only [all_iff, Allowed, priority]
  decide



def capped := exampleFile (initiativePayment 40) {lot with amount := some 45}
def cappedHigh : Sale := {low with price := 75}

theorem limitBinds :
    evaluate capped early = some ⟨part,45,low,cappedHigh,0,0⟩ ∧
    LaterBid capped early 45 ∧
    ∀ n, CanGet capped part 45 none n → CanGet capped part 45 early n := by
  have h : evaluate capped early = some ⟨part,45,low,cappedHigh,0,0⟩ := by rfl
  exact ⟨h,⟨⟨tick 3,75⟩,by decide,rfl,rfl,by decide⟩,(unharmed_iff _ _ _ h).mp rfl⟩

def retained := exampleFile (initiativePayment 40)
  {lot with term := {lot.term with contract := some .retain}} {agreementKeepsSecurity := true}



theorem noSecurity :
    (Selected.token retained.file).map (fun p =>
      (p.remaining,p.acquired.units,p.terms.security)) = some (60,40,none) ∧
    evaluate retained early = none := by
  exact ⟨rfl,rfl⟩

theorem invalidFile :
    evaluate (exampleFile (initiativePayment 100) lot) early = none ∧
    evaluate (exampleFile (initiativePayment 0) lot) early = none ∧
    evaluate (exampleFile {initiativePayment 40 with received := false} lot) early = none ∧
    evaluate (exampleFile (initiativePayment 40) {lot with amount := none}) early = none ∧
    evaluate (exampleFile (initiativePayment 40) {lot with ended := some (tick 4)}) early = none ∧
    evaluate (exampleFile (initiativePayment 40) Book.cover) early = none ∧
    evaluate {capped with inventory := standard.inventory} early = none ∧
    evaluate {standard with inventory := {standard.inventory with complete := false}} early = none ∧
    evaluate {standard with market := {bids with asset := 78}} early = none ∧
    evaluate {standard with market := {bids with deal := 18}} early = none ∧
    evaluate {standard with file := {standard.file with priority := .ratio}} early = none := by
  repeat' first | apply And.intro | rfl

def changed (cmd : Instruction) := evaluate standard (some {instruction with what := cmd})

theorem invalidOrder :
    changed ⟨20,7,77⟩ = none ∧ changed ⟨30,8,77⟩ = none ∧ changed ⟨30,7,78⟩ = none ∧
    evaluate standard (some {instruction with uid := 8}) = none ∧
    evaluate standard (some {instruction with deal := 18}) = none ∧
    evaluate standard (some {instruction with time := tick 5}) = none ∧
    evaluate standard (some {instruction with time := tick 0}) = none ∧
    evaluate {standard with market := {bids with bids := []}} early = none ∧
    evaluate {standard with market := {bids with bids := [⟨tick 1,0⟩]}} early = none ∧
    evaluate {standard with market := {bids with bids := [⟨⟨9,0⟩,45⟩]}}
      (some {instruction with time := ⟨9,1⟩}) = none := by
  repeat' first | apply And.intro | rfl



theorem staleAndDuplicate :
    evaluate {standard with market := {bids with bids :=
      [⟨tick 5,999⟩,⟨tick 4,75⟩,⟨tick 2,45⟩,⟨tick 2,45⟩,⟨tick 1,25⟩]}} early =
      some damage ∧
    evaluate standard (some {instruction with time := tick 4}) = some intact := by
  exact ⟨rfl,rfl⟩

end Dogma.CreditSafeguard.Tests
