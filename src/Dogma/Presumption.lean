import Dogma.EndEvents



set_option autoImplicit false
namespace Dogma.Receipt

structure DebtPaper where
  number : Key
  debt : Key
  madeBy : Person
  issuedTo : Person
  atTime : Moment
  deriving Repr, DecidableEq

def relates (b : Bond) (d : DebtPaper) (cut : Moment) :=
  d.debt == b.key && d.madeBy == b.debtor && d.issuedTo == b.creditor &&
    b.debtor != b.creditor && d.atTime.through cut

def Issued (b : Bond) (d : DebtPaper) (cut : Moment) :=
  d.debt = b.key ∧ d.madeBy = b.debtor ∧ d.issuedTo = b.creditor ∧
    b.debtor ≠ b.creditor ∧ d.atTime.through cut = true

theorem issued_iff (b : Bond) (d : DebtPaper) (cut : Moment) :
    relates b d cut = true ↔ Issued b d cut := by
  simp [relates,Issued,and_assoc]

structure Location where
  paper : Key
  heldBy : Person
  found : Moment
  original : Bool
  deriving Repr, DecidableEq

inductive Weight where
  | noInference | typicalUnpaid | presumedEnded | rebutted | contested
  deriving Repr, DecidableEq

def samePaper (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) :=
  relates b d x.found && x.paper == d.number && x.original && x.found.through t

def weight (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (contrary : Evidence) :=
  if !samePaper b d x t then Weight.noInference
  else if x.heldBy == b.debtor then
    match contrary with
    | .yes => .rebutted
    | .conflict => .contested
    | .no | .unknown => .presumedEnded
  else if x.heldBy == b.creditor then .typicalUnpaid else .noInference

def Paper (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) :=
  Issued b d x.found ∧ x.paper = d.number ∧ x.original = true ∧ x.found.through t = true

theorem paper_iff (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) :
    samePaper b d x t = true ↔ Paper b d x t := by
  simp [samePaper,Paper,issued_iff,and_assoc]

theorem presumption_iff (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (z : Evidence) :
    weight b d x t z = .presumedEnded ↔
      Paper b d x t ∧ x.heldBy = b.debtor ∧ (z = .unknown ∨ z = .no) := by
  simp only [weight,← paper_iff]
  cases samePaper b d x t <;> cases z <;>
    by_cases h : x.heldBy = b.debtor <;> simp [h] <;> split <;> simp

theorem rebuttal_iff (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (z : Evidence) :
    weight b d x t z = .rebutted ↔ Paper b d x t ∧ x.heldBy = b.debtor ∧ z = .yes := by
  simp only [weight,← paper_iff]
  cases samePaper b d x t <;> cases z <;>
    by_cases h : x.heldBy = b.debtor <;> simp [h] <;> split <;> simp

def dashboard (b : Bond) (xs : List (Item Delivery)) (d : DebtPaper) (x : Location)
    (t : Moment) (z : Evidence) :=
  (balance b t xs,weight b d x t z)

theorem invariant (b : Bond) (xs : List (Item Delivery)) (d e : DebtPaper)
    (x y : Location) (t : Moment) (z v : Evidence) :
    (dashboard b xs d x t z).1 = (dashboard b xs e y t v).1 := by rfl

namespace Archive

def claim := (EndScope.Archive.price 1).bond
def original : DebtPaper := ⟨40,17,10,20,⟨1,1⟩⟩
def found (holder : Nat) : Location := ⟨40,if holder == 1 then 10 else 20,⟨17,0⟩,true⟩
def remitted : Item Delivery := ⟨5,17,⟨15,0⟩,⟨17,10,20,.money 1,30000⟩⟩

def shown (day holder : Nat) :=
  dashboard claim [remitted] original (found holder) ⟨day,0⟩ .unknown

inductive Access where | priorLimit | learnedOn25
  deriving Repr, DecidableEq

def range (access : Access) (day seen holder start : Nat) :=
  let s := shown day holder
  let bank := s.1.openAmount
  let has := s.2 == .presumedEnded
  let known := decide (25 ≤ seen)
  let disputed := min bank (claim.units-start)
  let hi := if has && (access == .priorLimit || known) then disputed else bank
  (if has && !known then 0 else hi,hi)

theorem bounds (a : Access) (d seen holder start : Nat) :
    let q := range a d seen holder start
    q.1 ≤ q.2 ∧ q.2 ≤ (shown d holder).1.openAmount := by
  simp only [range]
  repeat' first | split | omega

theorem unaffected (d seen holder i j : Nat) (h : seen < 25) :
    range .learnedOn25 d seen holder i = range .learnedOn25 d seen holder j := by
  simp [range,Nat.not_le_of_gt h]

theorem same_after (d seen holder i : Nat) (h : 25 ≤ seen) :
    range .learnedOn25 d seen holder i = range .priorLimit d seen holder i := by
  simp [range,h]

theorem horizons :
    (shown 16 1).2 = .noInference ∧ (shown 18 0).2 = .typicalUnpaid ∧
    (shown 18 1).2 = .presumedEnded ∧
    (shown 18 1).1.openAmount = 90000 ∧
    weight claim original (found 1) ⟨18,0⟩ .yes = .rebutted ∧
    weight claim original {found 1 with paper:=41} ⟨18,0⟩ .no = .noInference ∧
    weight claim original {found 1 with original:=false} ⟨18,0⟩ .no = .noInference ∧
    weight claim {original with madeBy:=20} (found 1) ⟨18,0⟩ .no = .noInference ∧
    weight claim {original with debt:=18} (found 1) ⟨18,0⟩ .no = .noInference ∧
    range .priorLimit 18 20 1 90000 = (0,30000) ∧
    range .priorLimit 18 20 1 110000 = (0,10000) ∧
    range .learnedOn25 18 20 1 90000 = (0,90000) ∧
    range .learnedOn25 18 20 1 110000 = (0,90000) ∧
    range .learnedOn25 18 25 1 90000 = (30000,30000) ∧
    range .learnedOn25 18 25 1 110000 = (10000,10000) ∧
    range .learnedOn25 18 25 0 90000 = (90000,90000) := by
  repeat' first | apply And.intro | rfl

end Archive
end Dogma.Receipt
