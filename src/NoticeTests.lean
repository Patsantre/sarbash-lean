import Notice



set_option autoImplicit false
namespace Revision.Notice.Tests
open Life Life.Model Mixed

def rules : Rules :=
  { release := .establishedUnlessDeclined, afterRefusal := .residual,
    wording := .contextual, priority := .unresolved, contractualConsent := false,
    reading := ⟨.byPerson,.receipt,.receipt,.receipt,.together⟩,
    funds := .ownExpense, offsetBy := .counterparty }

def opening : Event := ⟨1,17,1,1,.opened⟩
def net (k n : Nat) : Event := ⟨k,17,1,k,.offsetApplied 2 n⟩
def history (debt : Nat) (tail : List Event) : Input :=
  ⟨⟨⟨17,1,2,3,4,debt,true⟩,1,opening :: tail⟩,some 1,rules⟩
def twice := history 2 [net 2 1, net 3 1]
def once := history 2 [net 2 1]

def statement (n : Nat) : B.Statement :=
  ⟨18,2,n,some ⟨1,3⟩,⟨1,3⟩,some true,some true,some true,some true,some true⟩

def dossier (s : B.Statement) (face : Nat) (same : Bool) : File :=
  { titles := fun k => if k = 18 then some ⟨2,face,⟨1,1⟩⟩ else none
    statements := fun k => if k = 8 ∨ k = 9 then some s else none
    ref := fun id => if id = 2 then some 8 else if id = 3 then some (if same then 8 else 9) else none }

def reused := dossier (statement 1) 2 true
def separate := dossier (statement 1) 2 false



theorem identity :
    (Life.Model.evaluate twice).map (fun a => (a.book.offset, a.book.remaining)) = .ok (2,0) ∧
    check once reused = .ok () ∧
    check twice reused = .error (.rejected 3 .statementLimit) ∧
    check twice separate = .ok () ∧
    check twice {separate with titles := fun _ => some ⟨2,1,⟨1,1⟩⟩} =
      .error (.rejected 3 .titleLimit) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem amount :
    check once (dossier (statement 2) 2 true) = .error (.rejected 2 .shortfall) ∧
    check (history 2 [net 2 2]) (dossier (statement 2) 2 true) = .ok () ∧
    check (history 2 [net 2 1]) (dossier (statement 2) 1 true) = .ok () ∧
    check (history 1 [net 2 1]) (dossier (statement 2) 2 true) = .ok () ∧
    check (history 1 [net 2 2]) (dossier (statement 2) 2 true) = .error (.rejected 2 .principal) ∧
    check (history 2 [net 2 0]) reused = .error (.rejected 2 .zero) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def partialFile (face : Nat) := {dossier (statement 2) face true with reading := .partialAmount}

theorem partialRows :
    check twice (partialFile 3) = .ok () ∧
    check (history 3 [net 2 1, net 3 2]) (partialFile 3) = .error (.rejected 3 .statementLimit) ∧
    check (history 3 [net 2 1, net 3 2]) (dossier (statement 3) 3 true) =
      .error (.rejected 2 .shortfall) :=
  ⟨rfl,rfl,rfl⟩

def cash := history 2 [⟨2,17,1,2,.paid 2 1 2 1⟩, net 3 1]
theorem paidFirst :
    (Life.Model.evaluate cash).map (fun a => (a.book.offset,a.book.remaining)) = .ok (1,0) ∧
    check cash (dossier (statement 2) 2 true) = .ok () ∧
    check (history 2 [⟨2,17,1,2,.paid 2 1 2 1⟩, net 3 2]) (dossier (statement 2) 2 true) =
      .error (.rejected 3 .principal) :=
  ⟨rfl,rfl,rfl⟩

theorem missingFacts :
    check (history 2 []) {} = .ok () ∧
    check once {} = .error (.missing 2 .reference) ∧
    check once {reused with statements := fun _ => none} = .error (.missing 2 .statement) ∧
    check once {reused with titles := fun _ => none} = .error (.missing 2 .title) ∧
    check once (dossier {statement 1 with allowed := none} 2 true) =
      .error (.missing 2 .allowed) ∧
    check once (dossier {statement 1 with allowed := some false} 2 true) =
      .error (.rejected 2 .allowed) ∧
    check once (dossier {statement 1 with valid := some false} 2 true) =
      .error (.rejected 2 .valid) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem time :
    check once (dossier {statement 1 with received := none} 2 true) =
      .error (.missing 2 .receipt) ∧
    check once (dossier {statement 1 with received := some ⟨1,4⟩} 2 true) =
      .error (.rejected 2 .receipt) ∧
    check once (dossier {statement 1 with known := ⟨1,4⟩} 2 true) =
      .error (.missing 2 .statement) ∧
    check once {reused with titles := fun _ => some ⟨2,2,⟨1,4⟩⟩} =
      .error (.rejected 2 .unavailable) ∧
    check (history 2 [⟨2,17,2,2,.offsetApplied 2 1⟩]) {} = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem parties :
    check once (dossier {statement 1 with byWhom := 1} 2 true) =
      .error (.rejected 2 .signer) ∧
    check {once with rules := {rules with offsetBy := .creditor}}
      (dossier {statement 1 with byWhom := 1} 2 true) = .ok () ∧
    check once (dossier {statement 1 with title := 17} 2 true) = .error (.missing 2 .title) ∧
    check once {reused with titles := fun _ => some ⟨3,2,⟨1,1⟩⟩} =
      .error (.rejected 2 .holder) ∧
    check once (dossier {statement 1 with reciprocal := some false} 2 true) =
      .error (.rejected 2 .reciprocal) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩



theorem cannotReuse (d : File) (k : Nat) (s : B.Statement)
    (first : d.ref 2 = some k) (second : d.ref 3 = some k)
    (doc : d.statements k = some s) (face : s.declared = 1) :
    check twice d ≠ .ok () := by
  intro ok
  have bound := statementLimit ok (xs := [opening,net 2 1,net 3 1]) (ys := []) rfl doc
  simp [spent,debit,opening,net,first,second,face] at bound

theorem barred :
    check once (dossier {statement 1 with homogeneous := some false} 2 true) =
      .error (.rejected 2 .homogeneous) ∧
    check once (dossier {statement 1 with termsMet := some false} 2 true) =
      .error (.rejected 2 .termsMet) ∧
    check once {reused with statements := fun _ => some {statement 1 with title := 17}
                            titles := fun _ => some ⟨2,2,⟨1,1⟩⟩} =
      .error (.rejected 2 .sameDebt) :=
  ⟨rfl,rfl,rfl⟩

end Revision.Notice.Tests
