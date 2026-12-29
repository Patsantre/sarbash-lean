import Dogma.FreedomShop
import Dogma.FreedomReview
import Dogma.ShopLibertyTests
set_option autoImplicit false
namespace Dogma.Freedom.Tests

inductive Trip where | offer | advertise
  deriving Repr, DecidableEq

def stop : Limit Trip :=
  ⟨9,5,.offer,⟨3,1⟩,⟨3,3⟩,.right,some true,some true⟩
def yard : Limit Trip := {stop with type:=.sphere}

def route (xs : List (Limit Trip)) : Dossier Trip :=
  ⟨⟨5,.offer,⟨3,2⟩,true⟩,xs,true,true,97⟩

theorem competing :
    both (route [])=true ∧
    both (route [{stop with intrudes:=some false}])=true ∧
    both (route [{stop with stands:=some false,intrudes:=none}])=true ∧
    conclusion (route [stop,yard]) .right=some false ∧
    economic (route [stop,yard])=some (some false) ∧
    conclusion (route [yard]) .right=some true ∧
    economic (route [yard])=some (some false) ∧
    both (route [yard])=false := by decide

theorem unknown :
    conclusion {route [] with rightsComplete:=false} .right=none ∧
    conclusion {route [stop] with rightsComplete:=false} .right=some false ∧
    conclusion (route [{stop with stands:=none}]) .right=none ∧
    conclusion (route [{stop with intrudes:=none}]) .right=none ∧
    conclusion (route [{stop with intrudes:=none},stop]) .right=some false ∧
    economic {route [] with request:=⟨5,.offer,⟨3,2⟩,false⟩}=none := by decide

theorem specific :
    both (route [{stop with claimant:=5}])=true ∧
    both (route [{stop with against:=8}])=true ∧
    both (route [{stop with act:=.advertise}])=true ∧
    both (route [{stop with last:=⟨3,1⟩}])=true ∧
    both (route [{stop with last:=⟨3,2⟩}])=false ∧
    both (route [{stop with first:=⟨3,3⟩}])=true := by decide

def row : Limit Object := ⟨20,10,.shop 4 7,⟨1,0⟩,⟨20,0⟩,.right,some true,some true⟩
theorem allOnOneFile :
    review (route [])=some ⟨some true,some (some true),true⟩ ∧
    review (route [yard])=some ⟨some true,some (some false),false⟩ ∧
    review (route [stop,{yard with stands:=none}])=some ⟨some false,some none,false⟩ ∧
    review (route [{stop with last:=⟨3,0⟩}])=none := by decide

def libertyResult (f : Shop.Liberty.File) xs known := Shop.Liberty.liberty (derived f xs known)
theorem stores :
    libertyResult Shop.Liberty.Tests.street [] true=some true ∧
    libertyResult Shop.Liberty.Tests.street [row] true=some false ∧
    libertyResult Shop.Liberty.Tests.street [{row with last:=⟨12,0⟩}] true=some true ∧
    libertyResult Shop.Liberty.Tests.street [row] false=some false ∧
    libertyResult Shop.Liberty.Tests.street [] false=none ∧
    libertyResult Shop.Liberty.Tests.bound [] true=none ∧
    Shop.Liberty.conclusion (derived Shop.Liberty.Tests.bound [] true)=some Shop.breach := by
  decide

end Dogma.Freedom.Tests
