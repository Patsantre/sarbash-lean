import Dogma.ReturnAssetScope
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1600000

namespace Dogma.Backing.Return.AssetReturn.Tests
open Obligations.Security
def obj : Bond := {Forms.advance with object:=.right 9, units:=3}
def body : Item Delivery := ⟨101,17,⟨1,1⟩,7,20,10,.right 9,3⟩
def back (n : Nat) (o : Object := .right 9) : Item Delivery :=
  ⟨102,17,⟨1,2⟩,7,10,20,o,n⟩
def check (xs : History) : Request :=
  ⟨⟨obj,xs⟩,⟨1,3⟩,⟨1,4⟩,some true,some true,some true,
    ⟨obj,⟨7,.pledge,true,some 2,false,false⟩⟩⟩
def showCase (r : Request) (v := Reading.relative) :=
  (read v r).map fun xs => xs.map fun (b,p,z) => (b,p.balance,p.due,z)
def how (xs : History) := showCase (check xs)
def sample := check [body]

theorem limits :
    collateral .relative sample.lane sample.note sample.cut false 0 sample.deadline obj=none ∧
    how [body]=some [(true,3,0,.accessory .restitution 2)] ∧
    how [body,back 2]=some [(true,1,0,.accessory .restitution 1)] ∧
    how [body,back 3]=some [(true,0,0,.absent)] ∧
    how [body,back 4]=none ∧
    how [body,back 2 (.right 8)]=some [(true,3,0,.accessory .restitution 2)] ∧
    how [body,{back 2 with what:={ (back 2).what with recipient:=21}}]=
      some [(true,3,0,.accessory .restitution 2)] := by
  repeat' first | apply And.intro | rfl

theorem separate :
    showCase {sample with property:=none} =
      some [(true,3,0,.accessory .restitution 2),(false,3,0,.absent)] ∧
    showCase {sample with property:=some false} = some [(false,3,0,.absent)] ∧
    showCase {sample with property:=none,related:=some false} =
      some [(false,3,0,.absent)] ∧
    showCase {sample with inKind:=some false}=none ∧
    showCase {sample with inKind:=none}=none ∧
    showCase sample .strict=some [(true,3,0,.absent)] ∧
    showCase {sample with note:={sample.note with named:={obj with object:=.right 8}}}=none ∧
    showCase {sample with note:={sample.note with conditions:={sample.note.conditions with
      effective:=false}}}=some [(true,3,0,.absent)] := by
  repeat' first | apply And.intro | rfl

theorem time :
    how [{back 1 with time:=⟨1,0⟩},body]=none ∧
    how [body,{back 1 with time:=⟨1,1⟩}]=none ∧
    how [body,{back 1 with uid:=101}]=none ∧
    how [body,{back 2 with time:=⟨1,4⟩}]=some [(true,3,0,.accessory .restitution 2)] ∧
    showCase {check [body,{back 2 with time:=⟨1,4⟩}] with cut:=⟨1,4⟩}=
      some [(true,1,1,.accessory .restitution 1)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Return.AssetReturn.Tests
