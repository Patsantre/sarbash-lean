import Dogma.SwapKindsChange
import Dogma.TemporaryUseTests

set_option autoImplicit false
namespace Dogma.SwapKinds.Tests
open Exchange Exchange.Dependency




def sample (qty k n : Nat) := fromTerm (price 60) (goods qty) (.receive k n)

theorem review4b :
    pair (sample 10 8 60) = true ∧ pair (sample 10 8 1) = true ∧
    pair (sample 10 8 0) = false ∧ pair (sample 10 8 61) = false ∧
    pair (sample 60 8 60) = true ∧ pair (sample 60 8 1) = true ∧
    pair (sample 60 8 0) = false ∧ pair (sample 60 8 61) = false ∧
    (sample 60 8 1).links = (sample 60 8 0).links ∧
    (sample 60 8 1).first.basis = (sample 60 8 0).first.basis ∧
    pair (strict (price 60) (goods 60) (.receive 8 1)) = true ∧
    pair (strict (price 60) (goods 60) (.receive 8 0)) = false ∧
    pair (sample 60 9 1) = false ∧
    pair (strict (price 60) (goods 60) (.receive 9 1)) = false := by decide

theorem changedOne :
    Character.Different (price 60) (.receive 8 1) (.receive 8 0) ∧
    (∀ b n, test b n (.receive 8 1) = test b n (.receive 9 1)) :=
  ⟨Character.ends (price 60) (goods 60) _ _ rfl rfl rfl,fun _ _ => rfl⟩

def terms : Paper :=
  ⟨goods 60,price 60,⟨1,0⟩,some 7,
    [⟨0,goods 60,.inReturn (price 60)⟩,⟨1,price 60,.inReturn (goods 60)⟩]⟩

def advanceOne := steps terms 1 0
def released := steps terms 0 0
def deliveryOne := steps terms 0 1

theorem inventory :
    Features terms ∧
    terms.left.answer = ⟨1,0,.doAct,.thing 9,60⟩ ∧
    terms.right.answer = ⟨0,1,.doAct,.money 1,60⟩ ∧
    Bilateral.exchange 7 0 1 terms.links (aims terms) = true ∧
    terms.links = (sample 60 8 1).links.reverse :=
  ⟨(content_iff terms).mp rfl,rfl,rfl,rfl,rfl⟩

theorem b921 (r : Reading) :
    Lost r terms advanceOne released ∧
    assess r terms deliveryOne = some .sale ∧
    assess r terms (steps terms 60 0) = some .sale ∧
    assess r terms (steps terms 61 0) = none ∧
    assess r terms {advanceOne with onLeft := .receive 9 1} = none := by
  cases r <;> exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem sameDuties :
    (∃ s, Realizes .influence terms advanceOne s ∧ Corresponds terms s) ∧
    (∀ s, ¬ Realizes .influence terms released s) ∧
    Constant terms.right released.onLeft ∧ Constant terms.left released.onRight := by
  have h := (b921 .influence).1
  obtain ⟨⟨s,x,_⟩,no⟩ := noSameSale h
  exact ⟨⟨s,x,x.1⟩,no,((removal_iff ..).mp h).2.2.2.2⟩




theorem onePayment :
    let xs := [sent (price 60) 1 3 ⟨2,2⟩]
    Trace.ordered xs = true ∧
    volume terms.right ⟨2,1⟩ xs = 0 ∧ volume terms.right ⟨2,2⟩ xs = 1 ∧
    test false 0 advanceOne.onLeft = false ∧ test false 1 advanceOne.onLeft = true ∧
    test false 0 released.onLeft = true ∧ test false 1 released.onLeft = true ∧
    opens terms.right terms.left advanceOne.onLeft xs ⟨2,1⟩ false = false ∧
    opens terms.right terms.left advanceOne.onLeft xs ⟨2,2⟩ false = true ∧
    opens terms.right terms.left (steps terms 60 0).onLeft xs ⟨2,2⟩ false = false := by
  repeat' first | apply And.intro | rfl

def calendar : File := ⟨terms,some advanceOne,⟨3,0⟩,⟨2,0⟩,{}⟩

theorem orderAlone (r : Reading) :
    inspect r calendar = (.rightFirst,some .sale) ∧
    inspect r {calendar with conditions := some released} = (.rightFirst,some .excluded) ∧
    inspect r {calendar with conditions := some dates} = (.rightFirst,some .excluded) ∧
    inspect r {calendar with conditions := none} = (.rightFirst,none) ∧
    inspect r {calendar with leftAt := ⟨2,0⟩} = (.together,some .sale) ∧
    inspect r {calendar with rightAt := ⟨4,0⟩} = (.leftFirst,some .sale) ∧
    inspect r {calendar with rightAt := ⟨4,0⟩, conditions := some deliveryOne} =
      (.leftFirst,some .sale) := by
  cases r <;> repeat' first | apply And.intro | rfl




def bypass : Clauses := {advanceOne with onLeft := .either .outside advanceOne.onLeft}
def wrongWords : Paper := {terms with words :=
  [⟨0,goods 60,.inReturn (price 59)⟩,⟨1,price 60,.inReturn (goods 60)⟩]}

theorem attacks :
    assess .influence terms (steps terms 1 1) = some .sale ∧
    assess .influence terms (steps terms 0 1) = some .sale ∧
    assess .influence terms bypass = some .sale ∧
    assess .required terms bypass = some .excluded ∧
    test true 0 bypass.onLeft = true ∧ test false 0 bypass.onLeft = false ∧
    linked .influence terms.left terms.right advanceOne = true ∧
    assess .influence {terms with convey := none} advanceOne = some .excluded ∧
    assess .influence wrongWords advanceOne = some .excluded ∧
    assess .influence {terms with right := {price 60 with creditor := 2}} advanceOne =
      some .excluded ∧
    assess .influence {terms with words := terms.words.reverse} advanceOne = some .sale := by
  repeat' first | apply And.intro | rfl




open Bilateral.Use.Tests in
theorem useCase :
    Bilateral.Use.chosen [s] signed s = true ∧
    history (back 3) = some (.returned true) ∧
    Bilateral.Use.inspect (now ⟨4,6⟩ [back 3]) = none ∧
    Bilateral.twoSided 7 10 20 .performances (usePaper s).links = true ∧
    ¬ Dependence .influence (usePaper s).left (usePaper s).right dates ∧
    assess .influence (usePaper s) dates = some .excluded := by
  have h := freeUse identity.1 .influence
  exact ⟨identity.1,rfl,rfl,h.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

def supplied : File := ⟨terms,some deliveryOne,⟨2,0⟩,⟨3,0⟩,{}⟩
def byAgreement := {supplied with rules := {suspend := {agreed := some 60}}}
def byLaw := {byAgreement with rules := {suspend := ⟨some 12,some 60⟩}}
def waiting := {supplied with conditions := some (steps terms 0 60)}
def part := [sent (goods 60) 20 3 ⟨2,1⟩]
def allGoods := part ++ [sent (goods 60) 40 4 ⟨4,0⟩]
def atCut (f : File) (whole : Bool) (xs : Batch.Entries) :=
  Post.measure .influence f 1 whole xs ⟨4,1⟩

theorem special :
    inspect .influence supplied = (.leftFirst,some .sale) ∧
    inspect .influence byAgreement = inspect .influence supplied ∧
    inspect .influence byLaw = inspect .influence supplied ∧
    inspect .influence waiting = inspect .influence supplied ∧
    atCut supplied false part = some (.fixed 40) ∧
    atCut byAgreement false part = some (.fixed 60) ∧
    atCut byLaw false part = some (.fixed 12) ∧
    atCut waiting true part = some (.deferred 60) ∧
    atCut waiting true allGoods = some (.fixed 0) ∧
    atCut byAgreement false allGoods = some (.fixed 0) ∧
    atCut {byAgreement with conditions := some released} false part = none ∧
    atCut {byAgreement with conditions := none} false part = none := by
  repeat' first | apply And.intro | rfl




theorem movements :
    let pay := sent (price 60) 60 2 ⟨2,0⟩
    let later := sent (goods 60) 60 3 ⟨3,0⟩
    let early := sent (goods 60) 60 3 ⟨1,2⟩
    let file := fun c a => toIntent .influence terms c a pay
    Trace.ordered [pay,later] = true ∧ Trace.ordered [early,pay] = true ∧
    Bilateral.Intent.movements (file advanceOne later) =
      Bilateral.Intent.movements (file released later) ∧
    Bilateral.Intent.received (file released later) = true ∧
    Bilateral.Intent.dealing (file advanceOne later) = true ∧
    Bilateral.Intent.dealing (file advanceOne early) = true ∧
    Bilateral.Intent.dealing (file released later) = false ∧
    Bilateral.Intent.separate (file released later) = false ∧
    (file {advanceOne with onLeft := .receive 9 1} later).tied = .unknown := by
  repeat' first | apply And.intro | rfl

end Dogma.SwapKinds.Tests
