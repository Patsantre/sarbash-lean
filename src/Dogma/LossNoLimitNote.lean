import Dogma.LossNoLimitRead
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Amount
open Pleading

inductive Note where
  | missingLimit | inconsistent | zeroRecorded | missingProof | invalidProof | outside
  | assessed (n m : Nat)
  deriving DecidableEq, Repr

def read (x : Case) (mode : Source) (a : Option Proof) (v : Rule)
    (r : Reading) (ps : List Petition) : Bool × Note :=
  let y := (report x mode a v r ps).2
  (lodged x r ps,
  match y with
  | some (n,m) => Note.assessed n m
  | none =>
    if mode=Source.unclear then .missingLimit
    else if !permitted x mode then .inconsistent
    else if x.terms.guaranty.totalPaymentLimit=some 0 then .zeroRecorded
    else match a with
      | none => .missingProof
      | some b => if certified x b then .outside else .invalidProof)

theorem note_iff (x mode a v r ps n m) :
    (read x mode a v r ps).2=.assessed n m ↔ (report x mode a v r ps).2=some (n,m) := by
  unfold read
  cases e : (report x mode a v r ps).2 with
  | some z => cases z; simp
  | none =>
    simp only
    split <;> try simp
    split <;> try simp
    split <;> try simp
    cases a <;> simp
    split <;> try simp

theorem legal (x mode a v r ps n m) :
    (read x mode a v r ps).2=.assessed n m ↔
    ∃ b, a=some b ∧ RightAt x mode b v r ps n m := by rw [note_iff,report_iff]

theorem conflict {x mode a v r ps} (p : mode≠.unclear)
    (q : permitted x mode=false) : (read x mode a v r ps).2=.inconsistent := by
  cases a <;> simp [read,report,money,readyAt,links,q,p]

theorem incomplete (x a v r ps) : (read x .unclear a v r ps).2=.missingLimit := by
  simp only [read,unclear]
  rfl

end Dogma.Personal.End.General.Damages.Amount
