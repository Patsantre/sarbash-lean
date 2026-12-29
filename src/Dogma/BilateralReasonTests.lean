import Dogma.BilateralReason
set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides.Reason.Tests
open Standard Quality
open TwoSides.Trials (proper different paper late terms5 due)
open Instruction.Tests (first)
def order (xs : List Standard.Rule) := {terms5 with atPlace:=xs}
def read (xs : List Standard.Rule) := assess (order xs) first due proper
def law : Standard.Rule := ⟨.law,11⟩
def text : Standard.Rule := ⟨.term,11⟩
def habit : Standard.Rule := ⟨.custom,11⟩

theorem sources :
    assessDelivery (order [law]) first due proper different =
      assessDelivery (order [text]) first due proper different ∧
    read [law] different=some ⟨1,2,(.no,.yes,.no),[.place law],false⟩ ∧
    read [text] different=some ⟨1,2,(.no,.yes,.no),[.place text],false⟩ ∧
    read [habit] different=some ⟨1,2,(.no,.yes,.no),[.place habit],false⟩ ∧
    read [law,habit,text] different=some ⟨1,2,(.no,.yes,.no),[.place law,.place text],false⟩ ∧
    read [law,⟨.ordinary,9⟩] proper=some ⟨1,2,(.yes,.yes,.yes),[],false⟩ ∧
    read [law,⟨.term,9⟩] proper=none := by
  repeat' first | apply And.intro | rfl

def gaps := {proper with paper:=none,complete:=false}
def delayed := {different with event:={different.event with act:={different.event.act with time:=⟨5,1⟩}},paper:=some late}
def short := {proper with event:={proper.event with act:={proper.event.act with what:={proper.event.act.what with units:=9}}}}
def other := {proper with event:={proper.event with act:={proper.event.act with what:={proper.event.act.what with recipient:=3}}}}

theorem evidence :
    read [law] gaps=some ⟨1,2,(.yes,.unknown,.unknown),[],false⟩ ∧
    read [law] {gaps with complete:=true}=some ⟨1,2,(.yes,.no,.no),[],true⟩ ∧
    read [law] delayed=some ⟨1,2,(.no,.no,.no),[.late,.place law],true⟩ ∧
    read [law] {delayed with paper:=some {late with time:=due}}=
      some ⟨1,2,(.no,.yes,.no),[.late,.place law],false⟩ ∧
    read [law] short=some ⟨1,2,(.no,.yes,.no),[.amount],false⟩ ∧
    read [law] other=some ⟨1,2,(.no,.unknown,.no),[.notDirect],false⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.SingleConform.TwoSides.Reason.Tests
