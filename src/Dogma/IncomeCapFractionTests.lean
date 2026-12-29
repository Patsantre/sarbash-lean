import Dogma.IncomeCapFraction
import Dogma.IncomeCapSecond
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Dogma.IncomeCap.Share.Tests
open Personal Personal.Promise Personal.Promise.Triangle
open Dogma.Backing.Schedule (Plan)




def t₁ : Moment := ⟨5,1⟩
def t₂ : Moment := ⟨10,1⟩
def cut0 : Moment := ⟨12,0⟩
def cut1 : Moment := ⟨12,1⟩


def contract100 : Sale.Terms := ⟨11,27,⟨2,0⟩,1,0,17,1,100,8,7⟩
def sold (xs : Journal) (v := 1) : Plan :=
  let page : Backing.Schedule.Page := ⟨v,contract100,t₁,40,t₂⟩
  ⟨Sale.fee contract100,1,Sale.transfer contract100,17,⟨1,11,⟨2,1⟩,⟨8,1,0,.thing 17,1⟩⟩,
   t₁,40,t₂,xs.map Posting.receipt,contract100,
   ⟨1,0,[],v,[⟨1,v⟩,⟨0,v⟩]⟩,⟨1,page⟩,⟨0,page⟩⟩

def entry (id n : Nat) (atTime due : Moment) : Posting :=
  ⟨⟨id,11,atTime,⟨7,0,1,.money 1,n⟩⟩,due⟩
def pair (a b : Nat) : Journal := [entry 2 a t₁ t₁,entry 3 b t₂ t₂]


def papers (which : Target) (cap : Option Nat := some 40) (rev := 1)
    (g : Moment := ⟨1,2⟩) (k : Moment := ⟨1,1⟩) (version := 1) : Papers :=
  let c : Personal.Promise.Triangle.Clause := ⟨100,⟨7,11,27,.agreement,0,1,.doAct,.money 1,100⟩,
    ⟨8,11,27,.agreement,1,0,.doAct,.thing 17,1⟩,t₁,40,t₂,2,cap,0,⟨2,0⟩⟩
  let a : Sheet := ⟨rev,version,which⟩
  ⟨⟨⟨1,c,k⟩,a⟩,⟨⟨2,c,g⟩,a⟩,.riskyPeriod,none⟩

def a40 := papers (.only t₁ 40)
def b60 := papers (.only t₂ 60)
def all40 := papers .price
def full := papers .price none
def suitFor (n : Nat) : Suit := ⟨1,2,100,7,.money 1,n⟩

def payFirst := pair 20 36 ++ [entry 4 10 cut1 t₁]
def paySecond := pair 31 25 ++ [entry 4 10 cut1 t₂]
def half : Clause := ⟨1,2,.down⟩
def up : Clause := ⟨1,2,.up⟩
def doc (w : Papers) (c := half) : Share.Writing := ⟨w,c,c⟩
def showAt (w : Share.Writing) (xs : Journal) (t:=cut0) :=
  (read w (sold xs) t xs).map fun z => (z.account.openAmount,z.exposed,z.request)

theorem bothHistories :
    showAt (doc full) payFirst = some (44,44,some (suitFor 22)) ∧
    showAt (doc full) payFirst cut1 = some (34,34,some (suitFor 17)) ∧
    showAt (doc full) paySecond = some (44,44,some (suitFor 22)) ∧
    showAt (doc full) paySecond cut1 = some (34,34,some (suitFor 17)) ∧
    showAt (doc {full with reason:=.otherSecurity}) paySecond cut1 =
      showAt (doc full) paySecond cut1 ∧
    showAt (doc (papers .price (some 20))) payFirst = some (44,44,some (suitFor 20)) ∧
    showAt (doc (papers .price (some 20))) payFirst cut1 = some (34,34,some (suitFor 17)) := by
  repeat' first | apply And.intro | rfl
theorem odd :
    showAt (doc a40) paySecond=some (44,9,some (suitFor 4)) ∧
    showAt (doc a40 up) paySecond=some (44,9,some (suitFor 5)) ∧
    showAt (doc a40) (pair 39 25)=some (36,1,none) ∧
    showAt (doc a40 up) (pair 39 25)=some (36,1,some (suitFor 1)) ∧
    showAt (doc a40 up) (pair 40 25)=some (35,0,none) ∧
    showAt (doc a40 ⟨1,0,.up⟩) paySecond=none ∧
    showAt (doc a40 ⟨3,2,.down⟩) paySecond=none ∧
    showAt ⟨a40,half,up⟩ paySecond=none ∧
    showAt ⟨a40,half,⟨2,4,.down⟩⟩ paySecond=none ∧
    showAt (doc {a40 with creditor:=b60.creditor}) paySecond=none := by
  repeat' first | apply And.intro | rfl
end Dogma.IncomeCap.Share.Tests
