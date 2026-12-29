import Dogma.AlertInformation
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Dogma.Personal.Alert.Information.Tests
open Against (book lack called paper)
open Transfer (credit)
def b : Transfer.Collateral.Case :=
  ⟨.literal,credit 40,⟨100,0,0,0,0⟩,⟨40,0,0,0,0⟩,[],⟨3,1⟩⟩
def quiet := {book with joined:=[]}
def before := {quiet with told:=[⟨0,2,22,1,⟨2,0⟩⟩]}
def after := {quiet with told:=[⟨0,2,22,1,⟨2,1⟩⟩]}
def options (f : File) (x:=Evidence.unknown) (y:=Evidence.unknown) :=
  possibilities f lack x y
def lose (f : File) (x:=Evidence.unknown) (y:=Evidence.unknown) (u:=called) :=
  risks .objection .claim .each b f lack u x y

theorem minds :
    options quiet=[(false,false),(false,true),(true,false),(true,true)] ∧
    options book=[(true,false),(true,true)] ∧
    options before=[(true,true)] ∧ options after=options quiet ∧
    options (paper 22) .no=[] ∧ options (paper 77)=options quiet ∧
    options quiet .no .yes=[(false,true)] ∧
    options quiet .conflict=[] ∧
    lose quiet=true ∧ lose book=false ∧ lose quiet .yes=false ∧
    lose before=false ∧ lose after=true ∧
    lose quiet .no .no {called with units:=41}=false := by
  repeat' first | apply And.intro | rfl

theorem triangle :
    stages (some ⟨1,0⟩) (some book.p.called) ⟨1,0⟩=(true,false) ∧
    stages none (some book.p.called) ⟨1,1⟩=(false,true) ∧
    can book.p ⟨1,1⟩ .inform=false ∧
    can book.p ⟨1,2⟩ .inform=true ∧ can book.p ⟨1,2⟩ .bringIn=false ∧
    can book.p ⟨1,3⟩ .bringIn=true ∧
    can {book.p with suit:=none} ⟨1,3⟩ .bringIn=false ∧
    summoned book.p ⟨1,3⟩ book.joined=false ∧ summoned book.p ⟨1,4⟩ book.joined=true ∧
    due .claim (paper 22) lack=true ∧ due .lawsuit (paper 22) lack=false ∧
    due .claim quiet lack=false ∧ due .lawsuit book lack=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Information.Tests
