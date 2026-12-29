import Dogma.OffsetRegisterTests
import NoticeTests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
namespace Dogma.Offset.Public.Exhibits
open Life Life.Ledger Mixed Revision Integrated
open Revision.Notice.Tests

def entry (i : Life.Model.Input) (d : Notice.File) : Integrated.Request :=
  Integrated.Tests.recorded ⟨i,{},d⟩
def check (i : Life.Model.Input) (d : Notice.File) :=
  (Integrated.evaluate (entry i d) Integrated.journal).map Report.answer
def totals (i : Life.Model.Input) (d : Notice.File) :=
  (check i d).toOption.map fun z =>
    (z.principal.book.remaining,z.principal.book.offset,z.principal.book.cash)
def data (r : Notice.Reading) (a b c d f : Option Bool) :=
  let s := {statement 1 with reciprocal:=a,homogeneous:=b,termsMet:=c,allowed:=d,valid:=f}
  {dossier s 1 true with reading:=r}

def options : List (Option Bool) := [none,some false,some true]
def grid (r : Notice.Reading) :=
  options.all fun a => options.all fun b => options.all fun c => options.all fun d =>
    options.all fun e =>
      let file := data r a b c d e
      (Notice.check once file).toOption.isSome ==
        (a==some true && b==some true && c==some true && d==some true && e==some true)

theorem allFlags : options.length^5=243 ∧ grid .whole=true ∧ grid .partialAmount=true := by
  exact ⟨rfl,rfl,rfl⟩

def otherTitle : Notice.File :=
  {Revision.Notice.Tests.separate with titles:=fun _ => some ⟨2,1,⟨1,1⟩⟩,statements:=fun k => some {statement 1 with title:=if k=9 then 19 else 18}}

def alternateSigner : Notice.File :=
  {otherTitle with statements:=fun k => some {statement 1 with title:=if k=9 then 19 else 18,byWhom:=1}}
def mirrored := {twice with rules:={twice.rules with offsetBy:=.creditor}}
def both : Notice.File :=
  {otherTitle with statements:=fun k => some {statement 1 with title:=if k=9 then 19 else 18,byWhom:=if k=9 then 1 else 2}}

theorem identity :
    totals twice reused=none ∧ totals twice Revision.Notice.Tests.separate=some (0,2,0) ∧
    totals twice {Revision.Notice.Tests.separate with titles:=fun _ => some ⟨2,1,⟨1,1⟩⟩}=none ∧
    totals twice otherTitle=some (0,2,0) ∧ check twice otherTitle=check twice Revision.Notice.Tests.separate ∧
    totals twice (partialFile 2)=some (0,2,0) ∧
    check twice otherTitle=check twice (partialFile 2) ∧
    otherTitle.ref 3=some 9 ∧ (partialFile 2).ref 3=some 8 ∧
    (otherTitle.statements 9).map B.Statement.title=some 19 ∧
    (Revision.Notice.Tests.separate.statements 9).map B.Statement.title=some 18 := by
  repeat' first | apply And.intro | rfl

theorem short :
    totals once (dossier (statement 2) 2 true)=none ∧
    totals once (partialFile 2)=some (1,1,0) ∧
    totals (history 2 [net 2 2]) (dossier (statement 2) 2 true)=some (0,2,0) ∧
    totals cash (dossier (statement 2) 2 true)=some (0,1,1) ∧
    totals (history 2 []) (dossier (statement 2) 2 true)=some (2,0,0) ∧
    totals (history 2 []) {}=some (2,0,0) ∧
    totals once {}=none ∧
    check once reused=check once (partialFile 2) ∧
    totals twice reused ≠ totals twice (partialFile 2) := by
  repeat' first | apply And.intro | rfl | decide

theorem parties :
    totals twice alternateSigner=none ∧ totals mirrored alternateSigner=some (0,2,0) ∧
    totals twice both=none ∧ totals mirrored both=none ∧
    totals twice {otherTitle with titles:=fun _ => some ⟨3,1,⟨1,1⟩⟩}=none := by
  repeat' first | apply And.intro | rfl

def evidence (proof delivery available : Nat) : Notice.File :=
  {reused with titles:=fun _ => some ⟨2,2,⟨1,available⟩⟩,statements:=fun _ => some {statement 1 with received:=some ⟨1,delivery⟩,known:=⟨1,proof⟩}}
theorem clock :
    totals once (evidence 3 3 3)=some (1,1,0) ∧
    totals once (evidence 1 2 3)=some (1,1,0) ∧
    totals once (evidence 3 2 1)=some (1,1,0) ∧
    totals once (evidence 3 4 1)=none ∧
    totals once (evidence 4 2 1)=none ∧
    totals once (evidence 1 2 4)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Public.Exhibits
