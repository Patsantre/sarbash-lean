import Dogma.CleaningBill
set_option autoImplicit false
namespace Dogma.Redress.Nature.Clean.Tests

def w : Work := ⟨0,2,3,81,true,true,some 8,true⟩
def visit (z := w) : Item Step := ⟨1,4,⟨11,1⟩,.visit z⟩
def pay (n : Nat) (d:=12) : Item Step := ⟨2,4,⟨d,1⟩,.bank ⟨22,2,3,.money 1,n⟩⟩
def now := Moment.mk 12 1
def next : List Nat := [1,2,3,4,5,6,7,8,9,10,11]
def view (xs : Journal) (t:=now) := review false xs t 11
def full (n : Nat) : Option Report := some ⟨33,n,days,[0]⟩
def passed (n : Nat) : Option Report := some ⟨22,n,next,[]⟩

theorem account :
    view []=full 33 ∧
    view [pay 33] ⟨12,0⟩=full 33 ∧
    view [pay 33]=full 0 ∧
    view [pay 8]=full 25 ∧
    view [visit w] ⟨11,0⟩=some ⟨22,22,days,[0]⟩ ∧
    view [visit w]=passed 22 ∧
    view [visit w,pay 22]=passed 0 ∧
    view [visit w,pay 33]=none ∧
    review true [] now 11=none ∧
    review false [] now 0=some ⟨0,0,days,[0]⟩ ∧
    review false [] now 12=none := by
  repeat' first | apply And.intro | rfl

theorem service :
    view [visit {w with washed:=false}]=full 33 ∧
    view [visit {w with arrived:=false}]=full 33 ∧
    view [visit {w with score:=some 7}]=full 33 ∧
    view [visit {w with score:=none}]=full 33 ∧
    view [visit {w with accepted:=false}]=full 33 ∧
    view [visit {w with room:=82}]=full 33 ∧
    view [visit {w with worker:=1}]=full 33 ∧
    view [visit {w with customer:=4}]=full 33 ∧
    view [visit {w with shift:=1}]=full 33 ∧
    view [{visit w with deal:=5}]=full 33 ∧
    view [visit {w with score:=some 7},pay 33]=full 0 := by
  repeat' first | apply And.intro | rfl

def again := {pay 13 with uid:=3,time:=⟨12,2⟩}
theorem partialPayments :
    view [pay 20,again] ⟨12,2⟩=full 0 ∧
    view [pay 21,again] ⟨12,2⟩=none ∧
    view [pay 21,again]=full 12 ∧
    view [pay 22 10]=none ∧
    view [pay 11 10]=full 22 ∧
    view [pay 0]=none ∧
    view [{pay 22 with deal:=1}]=none ∧
    view [⟨1,4,now,.bank ⟨22,2,4,.money 1,11⟩⟩]=none ∧
    view [⟨1,4,now,.bank ⟨7,2,3,.money 1,11⟩⟩]=none ∧
    view [visit w,{pay 22 with uid:=1}]=none ∧
    view [pay 22,visit w]=none := by
  repeat' first | apply And.intro | rfl

def last := Moment.mk 365 9
def feb := {visit {w with shift:=1} with uid:=3,time:=⟨32,0⟩}
theorem year :
    view [] last=some ⟨242,242,days,days⟩ ∧
    view [pay 242 31] last=some ⟨242,0,days,days⟩ ∧
    view [visit w,pay 22] last=some ⟨22,0,next,next⟩ ∧
    view [visit w,pay 22,feb] last=some ⟨22,0,next.drop 1,next.drop 1⟩ ∧
    view [visit w,pay 22,feb] ⟨37,1⟩=some ⟨22,0,next.drop 1,[]⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Clean.Tests
