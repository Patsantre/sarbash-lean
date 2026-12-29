import Dogma.NatureRemainder
set_option autoImplicit false
namespace Dogma.Redress.Nature.Remainder

theorem rejection (v x t es d) : consider v x t es d=some false ↔
    Intact x t es ∧ ¬ Text v x t es d := by
  rw [← recover,← lawful]
  unfold consider
  split <;> simp_all
theorem badFile (v x t es d) : consider v x t es d=none ↔ ¬ Intact x t es := by
  simp [consider,← lawful]

theorem exception (v x t es d k) (h : Intact x t es) (u : k ∈ x.exceptions) :
    consider v x t es d=some false := by
  refine (rejection ..).mpr ⟨h, fun a => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_⟩ := a
  simp [e] at u

theorem completed (v x t es d) (h : Intact x t es)
    (n : Nat) (g : Received x.contract t (past x t es) n) (u : x.contract.units≤n) :
    consider v x t es d=some false := by
  refine (rejection ..).mpr ⟨h, fun a => ?_⟩
  have y := accounted _ _ _ _ _ ((recover ..).mpr a)
  rw [←received_iff] at g
  omega

namespace Tests
open Trials
def lot := {Cases.part with units:=10}
def file : Trial := ⟨⟨1,0⟩,lot,⟨4,1⟩,none,[],[],true,false,false⟩
def given (i n : Nat) (p := 3) : Item Delivery :=
  ⟨i,4,⟨4,i⟩,⟨7,2,p,.thing 1,n⟩⟩
def recent := [given 2 3, given 4 7]
def ask (n : Nat) (x := file) (pos := 3) (es := recent) (v := reading) :=
  consider v x ⟨4,pos⟩ es {lot.answer with quantity:=n}
theorem shipment :
    ask 10 file 0=some false ∧ ask 10 file 1=some true ∧ ask 7 file 2=some true ∧
    ask 10=some false ∧ ask 7=some true ∧ ask 6=some false ∧
    ask 6 {file with parts:=true}=some true ∧ ask 8 {file with parts:=true}=some false ∧
    ask 7 file 4=some false ∧ ask 0 file 4=some false ∧
    ask 10 file 3 [given 2 3 8]=some true ∧
    ask 10 file 3 [{given 2 3 with deal:=6}]=some true ∧
    ask 10 file 3 [{given 2 3 with time:=⟨0,1⟩}]=none ∧
    ask 7 file 3 [given 2 3,given 2 3]=none ∧
    ask 7 {file with ended:=some ⟨4,3⟩}=some false ∧
    ask 7 {file with ended:=some ⟨4,4⟩}=some true ∧
    ask 7 {file with feasible:=false}=some false := by
  repeat' first | apply And.intro | rfl

theorem approval :
    ask 7 file 3 recent narrow=some false ∧
    ask 7 {file with express:=[.contract]} 3 recent narrow=some false ∧
    ask 7 {file with express:=[.code]} 3 recent narrow=some true ∧
    ask 7 {file with express:=[.law]} 3 recent narrow=some true ∧
    ask 7 {file with express:=[.nature]} 3 recent narrow=some true ∧
    ask 7 {file with exceptions:=[.code]}=some false ∧
    ask 7 {file with exceptions:=[.law]}=some false ∧
    ask 7 {file with exceptions:=[.contract]}=some false ∧
    ask 7 {file with exceptions:=[.nature]}=some false := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Nature.Remainder
