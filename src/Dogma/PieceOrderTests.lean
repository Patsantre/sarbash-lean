import Dogma.PieceOrderEntries
import Dogma.MixedPaymentTests



set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 21000
namespace Dogma.Amount.PieceOrder.Tests
open Components
open MixedPayment (Journal)

def b : Bond := ⟨31,42,51,.agreement,7,8,.doAct,.money 1,1000⟩
def wire (id pos n : Nat) : Item Delivery := ⟨id,42,⟨4,pos⟩,⟨31,7,8,.money 1,n⟩⟩
def file (es : List (Item Delivery)) : Data := ⟨b,awarded,⟨4,3⟩,es⟩
def once := file [wire 71 2 600]
def twice (n m : Nat) := file [wire 71 2 n,wire 72 3 m]
def stages (n : Nat) : List Lot := [⟨.capital,n⟩,⟨.costs,200⟩,⟨.charge,300⟩,⟨.capital,500-n⟩]
def sheet (n : Nat) : Document := ⟨61,42,⟨4,1⟩,⟨⟨b,7,8,[(.costs,.fee)]⟩,true,stages n⟩⟩
def draft := sheet 208
def command (n := 208) (v := Evidence.yes) : Instructions := .parts (sheet n) v
def ground (n : Nat) := LegalBasis.specific 61 (stages n)
def due : Parts := ⟨0,108,292,0⟩
def j : Journal := .post 71 ⟨200,192,208,0⟩ (.closed due)
def two : Journal := .post 71 ⟨0,0,208,0⟩ (.post 72 ⟨200,192,0,0⟩ (.closed due))
def moved : Journal := .post 71 ⟨1,0,208,0⟩ (.post 72 ⟨199,192,0,0⟩ (.closed due))
def usual : Journal := .post 71 ⟨200,300,100,0⟩ (.closed ⟨0,0,400,0⟩)

theorem staged :
    evaluate once (command 208)=some (ground 208,j) ∧
    evaluate (twice 208 392) (command 208)=some (ground 208,two) ∧
    evaluate (twice 209 391) (command 208)=some (ground 208,moved) ∧
    evaluate once (command 209)=some (ground 209,.post 71 ⟨200,191,209,0⟩ (.closed ⟨0,109,291,0⟩)) ∧
    evaluate once (command 207)=some (ground 207,.post 71 ⟨200,193,207,0⟩ (.closed ⟨0,107,293,0⟩)) ∧
    evaluate once (command 208 .no)=some (.prior .ordinary,usual) ∧
    evaluate once (.previous .silent)=some (.prior .ordinary,usual) ∧
    evaluate once (command 208 .unknown)=none ∧ evaluate once (command 208 .conflict)=none := by
  repeat' first | apply And.intro | rfl

theorem around :
    debit (stages 208) 207 1=⟨0,0,1,0⟩ ∧ debit (stages 208) 208 1=⟨1,0,0,0⟩ ∧
    debit (stages 208) 408 1=⟨0,1,0,0⟩ ∧ debit (stages 208) 708 1=⟨0,0,1,0⟩ ∧
    debit (stages 208) 207 502=⟨200,300,2,0⟩ ∧
    add (debit (stages 208) 0 209) (debit (stages 208) 209 391)=debit (stages 208) 0 600 := by
  repeat' first | apply And.intro | rfl

def alter (t : Pact.Term) := {draft with what:={draft.what with term:=t}}
def reject (d : Document) := evaluate once (.parts d .yes)=none
theorem phrases :
    reject (alter {draft.what.term with precedes:=[(.costs,.body)]}) ∧
    reject (alter {draft.what.term with precedes:=[(.body,.costs)]}) ∧
    reject (alter {draft.what.term with signedBy:=8}) ∧
    reject (alter {draft.what.term with loan:={b with key:=30}}) ∧
    reject {draft with time:=⟨4,2⟩} ∧ reject {draft with uid:=71} ∧
    reject {draft with what:={draft.what with lots:=(stages 208).take 3}} ∧
    reject {draft with what:={draft.what with lots:=(stages 208)++[⟨.capital,1⟩]}} ∧
    evaluate (file [wire 71 2 208,wire 71 3 392]) (command 208)=none ∧
    evaluate (file [wire 71 2 208,wire 72 2 392]) (command 208)=none ∧
    evaluate (file [wire 71 2 208,wire 72 3 792]) (command 208)=none := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Agreement once draft ∧ MixedPayment.Actual (once.old .silent) ∧
    Steps (stages 208) 0 once.payments j ∧
    Steps (stages 208) 0 (twice 209 391).payments moved ∧
    j.remaining=moved.remaining := by
  obtain ⟨p,q,_,h⟩ := (effective_iff ..).mp staged.1
  exact ⟨p,q,h,((effective_iff ..).mp staged.2.2.1).2.2.2,
    (sameAmount staged.1 staged.2.2.1 rfl).2⟩

end Dogma.Amount.PieceOrder.Tests
