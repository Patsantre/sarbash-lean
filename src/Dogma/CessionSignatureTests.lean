import Dogma.CessionSignatureRights
import Dogma.SecondDispositionJournalTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
namespace Dogma.Cession.SecondDisposition.Signatures.Check
open Holder.Document
open SecondDisposition.Tests (t3 t5 later debt signature book full missing revoked cash reused)



def sale (id who : Nat) (made given : Moment) (roll : AuthorityThen.Roll) : Offer :=
  let m : Move := ⟨id,18,8,14,11,who,given⟩
  let p := Exchange.Intention.sale 1 79 ⟨8,1⟩
  let d : Draft := ⟨m,9,debt,
    ⟨⟨id+200,id+600,id,.agreement,11,who,.doAct,.right 8,100⟩,
     ⟨id+300,id+600,id,.agreement,who,11,.doAct,.money 1,79⟩⟩⟩
  ⟨⟨debt,{m with date:=made},id+600,id+300,⟨11,who,true,true,100⟩,p,some p⟩,
    ⟨d,[signature d .assignor,signature d .assignee],roll,{}⟩⟩
def file : Case :=
  ⟨book,sale 101 12 ⟨2,1⟩ t3 missing,sale 102 13 ⟨5,0⟩ t5 full,⟨t5,t5⟩,[]⟩
def payments : Records :=
  {firstPrice:=some [⟨1051,701,t5,⟨401,12,11,.money 1,79⟩⟩],
   secondPrice:=some [⟨1052,702,t5,⟨402,13,11,.money 1,61⟩⟩]}
def contrary := {signature file.a.doc .assignor .no with seen:=t5}
def firstFile := arrange file (contrary::file.a.sale.proofs) file.c.sale.proofs
def beside (p : Proof) := arrange file file.a.sale.proofs (p::file.c.sale.proofs)
def laterFile := beside contrary
def preview (f : Journal.Finding) :=
  (f.together,f.rows.earlier.signatures,
   f.rows.earlier.transfer.map fun x => x.1.acquired.b.creditor,
   f.rows.later.transfer.map fun x => x.1.acquired.b.creditor,
   f.rows.later.claims.length,f.rows.later.priceBack)
def new (q : Case) := preview (read q payments)
def old (q : Case) := preview (Journal.read q payments)

theorem placed :
    old firstFile=(true,.conflict,none,none,0,none) ∧
    old laterFile=(true,.yes,some 12,none,1,some 61) ∧
    new firstFile=(true,.conflict,none,none,0,none) ∧
    new laterFile=(true,.conflict,none,none,0,none) ∧
    read firstFile payments=read laterFile payments := by
  refine ⟨rfl,rfl,rfl,rfl,relocate file contrary _ _ _⟩

def negative := arrange file [signature file.a.doc .assignee] (contrary::file.c.sale.proofs)
def firstLost := arrange file [signature file.a.doc .assignee] file.c.sale.proofs
def unpowered (q : Case) := {q with c:={q.c with sale:={q.c.sale with roll:=revoked}}}
def collision := {payments with secondPrice:=some [⟨1051,702,t5,⟨402,13,11,.money 1,61⟩⟩]}

theorem distinguish :
    new file=(true,.yes,some 12,none,1,some 61) ∧
    new (beside {contrary with seen:=later})=new file ∧
    new (beside {contrary with toParty:=13})=new file ∧
    new (beside {contrary with about:={file.a.doc with rev:=10}})=new file ∧
    new (beside {contrary with about:={file.a.doc with m:={file.a.doc.m with id:=103}}})=new file ∧
    new (beside {contrary with empowered:=false})=new file ∧
    new (SecondDisposition.Tests.asOf (beside {contrary with seen:=later}) t5 later)=new laterFile ∧
    new negative=(true,.no,none,some 13,0,none) ∧
    new firstLost=(true,.unknown,none,none,0,none) := by
  repeat' first | apply And.intro | rfl

theorem distinctBasis :
    new (unpowered laterFile)=(true,.conflict,none,none,1,some 61) ∧
    (read (unpowered laterFile) payments).rows.later.claims=[direct file.c] ∧
    new (unpowered file)=(true,.yes,some 12,none,2,some 61) ∧
    preview (read (unpowered file) collision)=(false,.yes,some 12,none,2,none) ∧
    preview (read (unpowered file) {payments with mode:=.together})=
      (true,.yes,some 12,none,2,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.SecondDisposition.Signatures.Check
