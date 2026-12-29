import EqAProtocol
set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Obligations.DebtAssumption (Decision Mode Running)
open Obligations.Surety (Moment)


def liableUnits (liable : Bool) (rest : Nat) := if liable then rest else 0

theorem ceiling_of (who k : Nat) (member primary : Bool) (n : Nat) :
    (liability who k (some member) primary n).ceiling = some (liableUnits member n) := by
  cases member <;> cases n <;> rfl

theorem primary_of (who k : Nat) (member primary : Bool) (n : Nat)
    (gate : primary = true ∨ member = false) :
    (liability who k (some member) primary n).asPrimary = some (liableUnits member n) := by
  rcases gate with rfl | rfl
  · cases member <;> cases n <;> rfl
  · cases primary <;> cases n <;> rfl

theorem amounts {x : Dossier} {e : Transfer.Evidence} {d : Decision} {a : Answer}
    (sides : oldView x e d = zView a.transfer) :
    let dn := liableUnits d.mode.owesOriginal a.book.remaining
    let nn := liableUnits d.mode.owesIncoming a.book.remaining
    a.original.ceiling = some dn ∧ a.incoming.ceiling = some nn ∧
    a.incoming.asPrimary = some nn ∧
    (d.mode ≠ .subsidiary → a.original.asPrimary = some dn) ∧
    (d.mode = .subsidiary → a.book.remaining > 0 → a.original.asPrimary = none) := by
  have forD : a.transfer.original = some d.mode.owesOriginal := (congrArg View.owesD sides).symm
  have forN : a.transfer.incoming = some d.mode.owesIncoming :=
    (congrArg (fun v => v.core.owesN) sides).symm
  have mode : a.transfer.mode? = kindOld x d := (congrArg View.kind sides).symm
  dsimp only [Answer.original,Answer.incoming]
  rw [forD,forN]
  refine ⟨ceiling_of _ _ _ _ _,ceiling_of _ _ _ _ _,primary_of _ _ _ _ _ (Or.inl rfl),?_,?_⟩
  · intro no
    apply primary_of
    rw [ordinaryD,mode]
    unfold kindOld
    cases m : d.mode <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  · intro sub pos
    simp [liability,ordinaryD,mode,kindOld,sub,Mode.owesOriginal,Nat.ne_of_gt pos]

def duty (who k u n : Nat) := Obligations.Money.paymentDuty who k (fun x => (u,x)) n



theorem claims_mature (f : OldFile) (q : Moment)
    (s : Running Nat Nat f.debt.claim.quantity) (d : Decision)
    (account : f.atTime q q = .ok (s,d))
    (dueD : f.statusFor f.agreement.ref.original q d.effective = .enforceable)
    (dueN : f.statusFor f.agreement.ref.incoming q d.effective = .enforceable) :
    let r := f.agreement.ref
    let n := s.account.remaining
    let left := if d.mode == .subsidiary then 0 else liableUnits d.mode.owesOriginal n
    let right := liableUnits d.mode.owesIncoming n
    (f.claims q q Prod.mk).map (fun c => (c.againstOriginal,c.againstIncoming)) =
      .ok (duty r.original r.creditor f.debt.claim.item left,
           duty r.incoming r.creditor f.debt.claim.item right) := by
  cases m : d.mode <;>
    simp [Obligations.DebtAssumption.File.claims,account,dueD,dueN,Option.elim,
      pure,Except.pure,bind,Except.bind,m,Mode.owesOriginal,Mode.owesIncoming,duty,liableUnits]
    <;> rfl



theorem claims_link {i : Input} {a : Answer} (z : Derivation i a)
    (law : Domain i.raw.terms i.rules (events i.raw))
    (o : Moment) (u : Nat) (ex : Obligations.ClaimTransfer.ExerciseTerms) (rows : List Entry) :
    let q := close i.raw
    let x := encodeOld i.raw q
    let f := file i.raw.terms x o u ex rows
    ∀ s d, f.atTime q q = .ok (s,d) → s.account.remaining = a.book.remaining →
      f.statusFor f.agreement.ref.original q d.effective = .enforceable →
      f.statusFor f.agreement.ref.incoming q d.effective = .enforceable →
      ∃ dn nn, a.original.ceiling = some dn ∧ a.incoming.asPrimary = some nn ∧
        (d.mode ≠ .subsidiary → a.original.asPrimary = some dn) ∧
        (f.claims q q Prod.mk).map (fun c => (c.againstOriginal,c.againstIncoming)) =
          .ok (duty a.original.person a.original.creditor u (if d.mode == .subsidiary then 0 else dn),
               duty a.incoming.person a.incoming.creditor u nn) := by
  intro q x f s d run bal dueD dueN
  obtain ⟨v,old,cmp⟩ := on_answer z law.1
  have same := file_with_rows q o u ex rows v old s d run
  subst v
  have sides := cmp.2.2.2.mpr law.2
  obtain ⟨dCap,_,nCap,pr,_⟩ := amounts sides
  have whoD : x.a.ref.original = a.original.person := congrArg (fun v => v.core.original) sides
  have whoN : x.a.ref.incoming = a.incoming.person := congrArg (fun v => v.core.incoming) sides
  have whoK : x.a.ref.creditor = a.original.creditor := congrArg (fun v => v.core.creditor) sides
  refine ⟨_,_,dCap,nCap,pr,?_⟩
  rw [claims_mature _ _ _ _ run dueD dueN,bal]
  rw [← whoD,← whoN,← whoK]
  have both : a.incoming.creditor = x.a.ref.creditor := whoK.symm
  rw [both];rfl

end Compare.A
