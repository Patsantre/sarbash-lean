import Dogma.Ceilings
set_option autoImplicit false
namespace Dogma.Redress.Cap



def code (v e s c) :=
  if !evades (selected e s) c then 2
  else if void400 v e s c then 3 else if void401 e c then 4
  else if c.otherBar then 5 else 1

def sheet (v e s c t) :=
  let n := due v e s c t
  [code v e s c,full e,n,if n>0 then 1 else 0]

theorem threshold (e s c v t) (h : (selected e s).bind Law.upper=some c.cap) :
    code v e s c=2 ∧ due v e s c t=statutory e s := by
  have le : statutory e s≤c.cap := by
    cases a : selected e s with
    | none => simp [a] at h
    | some b =>
      simp [a] at h
      simp [statutory,a,h]
      exact Nat.min_le_right _ _
  simp [code,evades,h, due,Nat.min_eq_left le]

theorem floor (e s c v t) (h : statutory e s≤c.cap) : due v e s c t=statutory e s := by
  simp [due,Nat.min_eq_left h]

namespace Trials
def t := Moment.mk 6 0
def loss (n : Nat) : Entry := ⟨{Cases.incident with event:=⟨4,0⟩},17,1,n,0,true,true⟩
def law (n : Nat) : Law := ⟨33,.kind 17,.losses,some n,false⟩
def clause (n d : Nat) (a u i : Bool) : Clause := ⟨4,7,2,3,n,⟨d,0⟩,a,u,i,false⟩
def simple (m n cost i : Nat) :=
  sheet .author (loss cost) (some (law m)) (clause n 1 false false (i==1)) t
def protectedRow (z a u d : Nat) :=
  sheet .author (loss 100) (if z==1 then some (law 80) else none) (clause 30 d (a==1) (u==1) false) t

def entry := {loss 40 with profit:=60, incident:={Cases.incident with event:=⟨4,2⟩}}
def b := clause 30 1 true false false
def restriction := some (law 80)
def amount (v c) := due v entry restriction c t

theorem cases400 :
    statutory entry none=100 ∧ statutory entry restriction=80 ∧
    statutory entry (some {law 80 with actualOnly:=true})=40 ∧
    statutory entry (some {law 80 with area:=.activity 2})=100 ∧
    statutory entry (some {law 80 with area:=.activity 1})=80 ∧
    statutory entry (some {law 80 with item:=.penalty})=100 ∧
    amount .author b=80 ∧ amount .common b=30 ∧
    amount .common {b with consumer:=true}=80 ∧
    amount .author {b with consumer:=true,adhesion:=false}=80 ∧
    amount .author {b with adhesion:=false}=30 ∧
    amount .author {b with adhesion:=false,otherBar:=true}=80 ∧
    amount .author {b with signed:=⟨4,1⟩}=80 ∧
    amount .author {b with signed:=⟨4,2⟩}=30 ∧
    amount .author {b with signed:=⟨4,3⟩}=30 ∧
    amount .common {b with debt:=9}=80 ∧ amount .common {b with signed:=⟨7,1⟩}=80 ∧
    due .author entry none b t=30 ∧
    simple 80 60 40 0=[1,40,40,1] ∧ simple 80 60 40 1=[4,40,40,1] ∧
    simple 80 0 100 0=[1,100,0,0] ∧ simple 80 0 100 1=[4,100,80,1] ∧
    void400 .author entry restriction {b with intent:=true}=true ∧
    void401 entry {b with intent:=true}=true := by
  repeat' first | apply And.intro | rfl

theorem particular :
    let same := some {law 80 with area:=.breach 17 .missing}
    let elseCase := some {law 80 with area:=.breach 17 .defective}
    let broad := some {law 80 with area:=.activity 1}
    void400 .author entry restriction {b with debt:=9}=false ∧
    void401 entry {b with debt:=9,intent:=true}=false ∧
    void401 entry {b with beneficiary:=9,intent:=true}=false ∧
    void400 .author entry same b=true ∧ void400 .author entry elseCase b=false ∧
    void400 .author entry broad b=false ∧ statutory entry broad=80 ∧
    due .author entry same b t=80 ∧ due .author entry elseCase b t=30 ∧
    due .author entry broad b t=30 ∧ due .author entry broad {b with intent:=true} t=80 ∧
    void400 .author entry (some {law 80 with upper:=none}) b=false := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Redress.Cap
