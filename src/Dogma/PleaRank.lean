import Dogma.PleaOffset
import Obligations.SuretySubrogation
set_option autoImplicit false
namespace Dogma.Personal.Rank
open Competition
open Obligations.Surety (Heir Balances Distribution)

structure Estate where
  heir : Person
  death : Moment
  passes : Bool
  accepted : Bool
  inherited : Nat
  spentElsewhere : Nat
  deriving Repr, DecidableEq

def remaining (s : Estate) := s.inherited-s.spentElsewhere
def possible (s : Estate) (n : Nat) := min n (remaining s)
def record (s : Estate) : Heir Person := ⟨s.heir,s.inherited,s.spentElsewhere⟩
def dossier (s : Estate) (atTime : Moment) (d c p refunded : Nat) :=
  if s.passes && s.accepted && s.death.through atTime &&
      decide (p≤min d c ∧ refunded≤possible s p) then
    some (min d c,d-p,p,possible s p-refunded,p-refunded)
  else none

theorem estate_iff (s : Estate) (atTime : Moment) (d c p r demand debt title left net : Nat) :
    dossier s atTime d c p r=some (demand,debt,title,left,net) ↔
    (s.passes=true ∧ s.accepted=true ∧ s.death.through atTime=true) ∧
    (p≤d ∧ p≤c ∧ r≤p ∧ r≤remaining s ∧ demand=min d c ∧ debt+p=d ∧
    title=p ∧ left+r=(record s).available p ∧ net+r=p) := by
  simp [dossier,Heir.available,record,possible,remaining,and_assoc]
  intro _ _ _;omega

theorem leastLoss (s : Estate) (p r : Nat) (h : r≤possible s p) :
    p-remaining s≤p-r ∧ (p-r=p-remaining s ↔ r=possible s p) := by
  simp only [possible] at *;omega

inductive Asset where | free | pledge | security
  deriving Repr, DecidableEq
inductive FreeRule where | openChoice | analogy | proportional
  deriving Repr, DecidableEq
def field (v : FreeRule) (s : Asset) (r : Rights) (n : Nat) :=
  match s with
  | .pledge => outcomes .originalFirst r n
  | .security => outcomes .protectsAlone r n
  | .free =>
    let cases := (plan n r.original r.successor).map (fun (x : Nat × Nat) => Award.mk x.1 x.2)
    match v with
    | .openChoice => cases
    | .analogy => outcomes .originalFirst r n
    | .proportional => cases.filter (fun x => decide (x.old*r.successor=x.fresh*r.original))

theorem pledge (v : FreeRule) (r : Rights) (n : Nat) (x : Award) :
    x ∈ field v .pledge r n ↔ first r n=x := first_iff r n x

theorem nonharm (v : FreeRule) (r : Rights) (n : Nat) (x : Award) :
    x ∈ field v .security r n ↔ first r n=x := (alone_iff r n x).trans (first_iff r n x)

theorem open_iff (r : Rights) (n : Nat) (x : Award) :
    x ∈ field .openChoice .free r n ↔
      x.old≤r.original ∧ x.fresh≤r.successor ∧ x.old+x.fresh=capacity r n := by
  cases x
  simp [field,List.mem_map,capacity]
  constructor
  · rintro ⟨⟨a,b⟩,m,rfl,rfl⟩;exact (plan_iff _ _ _ _ _).mp m
  · intro h; exact ⟨(_,_),(plan_iff ..).mpr h,rfl,rfl⟩

theorem ratio_iff (r : Rights) (n : Nat) (x : Award) :
    x ∈ field .proportional .free r n ↔ x ∈ field .openChoice .free r n ∧
      x.old*r.successor=x.fresh*r.original := by
  simp [field,List.mem_filter]

theorem past (r : Rights) (n : Nat) (d : Distribution)
    (h : (Balances.mk r.original r.successor).distribute n=.ok d) :
    d.toSurety=(first r n).fresh ∧ (0<d.toSurety → d.remaining.originalCreditor=0) :=
  Obligations.Surety.originalPriority _ _ _ h

def agreement (r : Rights) (n k : Nat) :=
  let useful := capacity r n
  if k ≤ useful ∧ k ≤ r.successor ∧ useful-k ≤ r.original then
    some (Award.mk (useful-k) k) else none

theorem limits (r : Rights) (n k : Nat) (x : Award) :
    agreement r n k=some x ↔ x ∈ field .openChoice .free r n ∧ x.fresh=k := by
  rw [open_iff];cases x;simp [agreement];omega

def after (a b n : Nat) :=
  (plan n a b).map (fun x => (a-x.1,b-x.2,x.1+x.2))
theorem after_iff (a b n x y z : Nat) :
    (x,y,z) ∈ after a b n ↔ x≤a ∧ y≤b ∧ z=min n (a+b) ∧ x+y+z=a+b := by
  simp [after,List.mem_map,plan_iff]
  constructor
  · rintro ⟨⟨u,v⟩,h,g⟩;rw [plan_iff] at h;dsimp at g;omega
  · intro h;exact ⟨(a-x,b-y),(plan_iff ..).mpr (by omega),by dsimp;omega⟩

def exampleEstate : Estate := ⟨4,⟨3,0⟩,true,true,40,0⟩
def today : Moment := ⟨4,1⟩
theorem contrasts :
    dossier exampleEstate today 50 50 50 40=some (50,0,50,0,10) ∧
    dossier {exampleEstate with spentElsewhere:=10} today 50 50 50 30=some (50,0,50,0,20) ∧
    dossier exampleEstate today 50 50 50 20=some (50,0,50,20,30) ∧
    dossier {exampleEstate with passes:=false} today 50 50 50 40=none ∧
    field .openChoice .pledge ⟨5,5⟩ 6=[⟨5,1⟩] ∧
    field .proportional .free ⟨5,5⟩ 6=[⟨3,3⟩] ∧
    field .analogy .free ⟨5,5⟩ 6=[⟨5,1⟩] ∧
    ⟨1,5⟩ ∈ field .openChoice .free ⟨5,5⟩ 6 ∧
    ⟨3,3⟩ ∉ field .openChoice .security ⟨5,5⟩ 6 ∧
    agreement ⟨5,5⟩ 6 3=some ⟨3,3⟩ ∧
    field .openChoice .pledge ⟨5,5⟩ 10=[⟨5,5⟩] ∧
    (0,0,1) ∉ after 1 1 1 ∧ (0,1,1) ∈ after 1 1 1 ∧ (1,0,1) ∈ after 1 1 1 := by repeat' first | apply And.intro | decide
end Dogma.Personal.Rank
