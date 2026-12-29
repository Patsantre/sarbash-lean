import Dogma.TemporaryUse
set_option autoImplicit false
namespace Dogma.Bilateral.Use.Tests

def s : Agreement := ⟨17,7,10,20,6,11,12,⟨1,1⟩,⟨4,4⟩,true⟩
def signed : Origin.Assembly := ⟨10,20,[],17,[⟨10,17⟩,⟨20,17⟩]⟩
def give : Item Delivery := ⟨1,7,⟨2,1⟩,⟨11,10,20,.thing 6,1⟩⟩
def back (pos : Nat) : Item Delivery := ⟨2,7,⟨4,pos⟩,⟨12,20,10,.thing 6,1⟩⟩
def now (t : Moment) (xs : List (Item Delivery)) : File := ⟨[s],signed,s,t,xs⟩
def history (x : Item Delivery) := inspect (now ⟨4,6⟩ [give,x])

theorem identity :
    chosen [s] signed s=true ∧
    different .object s=false ∧ different .act s=true ∧
    twoSided 7 10 20 .performances (links s)=true ∧
    chosen [s] signed {s with thing:=8}=false ∧
    chosen [s] {signed with votes:=[⟨10,17⟩,⟨20,18⟩]} s=false ∧
    chosen [s] {signed with votes:=⟨20,17⟩::signed.votes} s=false ∧
    chosen [{s with free:=false}] signed {s with free:=false}=false ∧
    chosen [s,s] signed s=false := by
  repeat' first | apply And.intro | rfl

theorem usePeriod :
    inspect (now ⟨1,1⟩ [give])=some .promised ∧
    inspect (now ⟨2,1⟩ [give])=some .mayUse ∧
    inspect (now ⟨4,4⟩ [give,back 5])=some .mayUse ∧
    inspect (now ⟨4,5⟩ [give])=some .returnDue ∧
    history (back 3)=some (.returned true) ∧
    history (back 4)=some (.returned true) ∧
    history (back 5)=some (.returned false) ∧
    history {back 3 with what:=⟨12,20,10,.thing 7,1⟩}=none ∧
    history {back 3 with what:=⟨12,10,20,.thing 6,1⟩}=none ∧
    history {back 3 with uid:=1}=none ∧
    inspect (now ⟨4,6⟩ [back 3])=none := by
  repeat' first | apply And.intro | rfl

def more := (links s) ++ [⟨{outbound s with key:=22,object:=.service 3},.supporting⟩]
theorem many :
    whole 7 10 20 more=true ∧ (side 7 10 20 more).length=2 ∧
    (side 7 20 10 more).length=1 ∧
    whole 7 10 20 (⟨{inbound s with creditor:=30},.main⟩::more)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Bilateral.Use.Tests
