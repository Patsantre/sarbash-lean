import Dogma.WholeDelivery
set_option autoImplicit false
namespace Dogma.Instalments.Whole

def goods : Facts := ⟨true,true,true,.silent,false⟩
def canvas : Facts := ⟨false,false,false,.silent,false⟩
def pay : Facts := ⟨true,true,false,.silent,false⟩
def ship (a : Facts) (c := setOfGoods false) (v := Reading.preserveBoth) :=
  decidePart .ordinary (applyTo v a c) (piece 50)

theorem sameGoods :
    ship goods = .mustBeWhole ∧ reasons goods = [.setRule] ∧
    ship {goods with term:=.concurrent} = .mustBeWhole ∧
    reasons {goods with term:=.concurrent} = [.setRule,.agreement] ∧
    reasons {pay with term:=.concurrent} = [.agreement] ∧
    ship {goods with term:=.several} = .mayRefuse ∧
    ship {goods with term:=.several}
      {setOfGoods false with provisions:=[⟨.terms,7,some 2,some 50⟩]} = .mustAccept ∧
    ship {goods with term:=.several}
      {setOfGoods false with provisions:=[⟨.terms,7,some 3,some 50⟩]} = .mayRefuse ∧
    ship {goods with term:=.several,statute:=true}
      {setOfGoods false with provisions:=[⟨.terms,7,some 2,some 50⟩]} = .clash := by decide

theorem artwork :
    ship canvas = .losesFunction ∧
    ship canvas (v:=.loseBoth) = .losesFunction ∧
    decidePart .ordinary (applyTo .preserveBoth pay price) (offer 50 2) = .mayRefuse ∧
    ship {canvas with intact:=true} = .losesFunction ∧
    ship {canvas with intact:=true} (v:=.loseBoth) = .mayRefuse ∧
    reasons {goods with functional:=false} = [.functionLost,.setRule] ∧
    ship {goods with functional:=false} = .losesFunction := by decide
end Dogma.Instalments.Whole
