import Dogma.SuretyCalendar
set_option autoImplicit false
namespace Dogma.Personal.Period.Year.Test
open Days

def exampleCase : Case := ⟨81,11,2,3,jan,feb,some (jan.serial+39)⟩
def pastDue : Case := {exampleCase with signed:=feb,due:=jan,acceleration:=none}
def after : Case := {pastDue with signed:=⟨2025,2,1,by decide⟩}
def suit (n : Nat) : Act := ⟨81,11,2,3,jan.serial+n,.suit⟩
def trial (a : Case) (xs : List Act) (v : Start := .due)
    (closedDay := false) (early := false) (time := 500) :=
  effective (cal closedDay) v early a xs (jan.serial+time)

theorem differing :
    last (cal false) .due pastDue=jan.serial+366 ∧
    last (cal false) .laterSigning pastDue=jan.serial+424 ∧
    trial pastDue [suit 400]=false ∧ trial pastDue [suit 400] .laterSigning=true ∧
    trial pastDue [suit 58]=false ∧ trial pastDue [suit 59]=true ∧
    trial pastDue [suit 366]=true ∧ trial pastDue [suit 367]=false ∧
    trial after [suit 400]=false ∧ trial after [suit 400] .laterSigning=true := by
  repeat' first | apply And.intro | rfl

theorem interval :
    trial exampleCase [suit 58]=false ∧ trial exampleCase [suit 59]=true ∧
    trial exampleCase [suit 424]=true ∧ trial exampleCase [suit 425]=false ∧
    trial exampleCase [suit 425] .due true=true ∧ trial exampleCase [suit 426] .due true=false ∧
    trial exampleCase [suit 39] .due false true=true ∧
    trial exampleCase [suit 38] .due false true=false ∧
    trial exampleCase [suit 39] .due false false=false ∧
    trial exampleCase [suit 424] .due false true=true ∧
    trial exampleCase [suit 425] .due false true=false := by
  repeat' first | apply And.intro | rfl

def others := [{suit 80 with main:=12},{suit 80 with security:=82},
  {suit 80 with by_:=1},{suit 80 with against:=4}]
def words := [Action.restore,.recognition,.suspension,.letter,.renewal].map
  (fun op => {suit 390 with kind:=op})

theorem parties :
    trial exampleCase others=false ∧ trial exampleCase words=false ∧
    trial exampleCase (words++others++[suit 420])=true ∧
    trial exampleCase [suit 420] .due false false 423=true ∧
    trial exampleCase [] .due false false 423=true ∧
    trial exampleCase [] .due false false 424=false ∧
    counts (cal false) .due false exampleCase (jan.serial+390) (suit 420)=false := by
  repeat' first | apply And.intro | rfl

def mf : Facts := ⟨0,.written 1,none,none,3,2,81⟩
def mfile (m : Nat) : Filing := ⟨81,2,3,m,.lawsuit⟩



theorem coarser :
    live {} mf [mfile 1] 16=true ∧
    trial exampleCase [suit 58]≠live {} mf [mfile 1] 16 ∧
    trial exampleCase [suit 59]=live {} mf [mfile 1] 16 := by
  exact ⟨rfl,by decide,rfl⟩

end Dogma.Personal.Period.Year.Test
