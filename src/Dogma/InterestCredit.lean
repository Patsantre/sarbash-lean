import Dogma.CompoundTests



set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 4100000
namespace Dogma.Overdue.Compound.Credit

structure Ledger where
  balance : State
  outside : Nat
  deriving Repr, DecidableEq

def start : Ledger := ⟨⟨0,0,0⟩,0⟩
def advance (compound roll : Bool) (s : Ledger) (p : Period) :=
  let z := step compound s.balance p
  if roll then Ledger.mk z s.outside
  else ⟨{z with paid:=min z.paid z.matured},s.outside+(z.paid-z.matured)⟩

def runFrom (c a : Bool) (s : Ledger) (ps : List Period) :=
  ps.foldl (advance c a) s

def read (c a : Bool) (ps : List Period) := runFrom c a start ps
def amounts : List Period → Nat
  | [] => 0
  | p::ps => p.interestPaid + amounts ps
def credited (s : Ledger) := min s.balance.paid s.balance.matured
def waiting (s : Ledger) := s.balance.paid-s.balance.matured
def due (s : Ledger) := s.balance.matured-s.balance.paid

theorem one (c a s p) :
    let n := advance c a s p
    n.balance.paid+n.outside=s.balance.paid+s.outside+p.interestPaid ∧
    (a=false → n.balance.paid≤n.balance.matured) ∧
    n.balance.earned=s.balance.earned+
      unitPrice (p.capital+added c s.balance p) p.perTenThousand := by
  cases a <;> simp [advance,step] <;> omega

theorem across (c a s ps) :
    let r := runFrom c a s ps
    r.balance.paid+r.outside=s.balance.paid+s.outside+amounts ps ∧
    (a=false → s.balance.paid≤s.balance.matured → r.balance.paid≤r.balance.matured) := by
  induction ps generalizing s with
  | nil => simp [runFrom,amounts]
  | cons p ps ih =>
    have q := one c a s p
    have f := ih (advance c a s p)
    simp only [runFrom,List.foldl_cons,amounts] at q f ⊢
    exact ⟨by omega,fun h _ => f.2 h (q.2.1 h)⟩

theorem conservation (c a ps) :
    let r := read c a ps
    credited r + waiting r + r.outside = amounts ps ∧
    credited r + due r = r.balance.matured ∧
    (a=false → waiting r=0) := by
  have q := across c a start ps
  change (read c a ps).balance.paid+(read c a ps).outside=0+0+amounts ps ∧
    (a=false → 0≤0 → (read c a ps).balance.paid≤(read c a ps).balance.matured) at q
  dsimp only [credited,waiting,due]
  exact ⟨by omega,by omega,fun v => by have h := q.2 v (Nat.le_refl _); omega⟩

theorem forward (c s ps) : runFrom c true s ps=⟨fromState c s.balance ps,s.outside⟩ := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simpa only [advance,runFrom,List.foldl_cons,fromState,if_true] using
      ih ⟨step c s.balance p,s.outside⟩

theorem previous (c ps) : read c true ps=⟨run c ps,0⟩ := forward c start ps



inductive Ordinary (c : Bool) : State → List Period → Prop
  | nil (s) : Ordinary c s []
  | cons {s : State} {p : Period} {ps : List Period} : (step c s p).paid≤(step c s p).matured →
      Ordinary c (step c s p) ps → Ordinary c s (p::ps)

theorem unaffected (c s ps) (h : Ordinary c s ps) :
    runFrom c false ⟨s,0⟩ ps=⟨fromState c s ps,0⟩ := by
  induction h with
  | nil => rfl
  | @cons s p ps k _ ih =>
    have z : advance c false ⟨s,0⟩ p=⟨step c s p,0⟩ := by
      simp [advance,Nat.min_eq_left k,Nat.sub_eq_zero_of_le k]
    simp only [runFrom,List.foldl_cons,z,fromState] at ih ⊢
    exact ih

def options (t : Terms) (permission : Evidence) (ps : List Period) :=
  (permitted t).options.bind fun c =>
    permission.options.map fun a => (c,a,read c a ps)

theorem options_iff (t e ps c a z) : (c,a,z) ∈ options t e ps ↔
    (permitted t).allows c=true ∧ e.allows a=true ∧ read c a ps=z := by
  simp only [options,Joint.collect,List.mem_map,Prod.mk.injEq,Evidence.option_iff]
  constructor
  · rintro ⟨_,h,_,j,rfl,rfl,rfl⟩
    exact ⟨h,j,rfl⟩
  rintro ⟨h,j,rfl⟩
  exact ⟨_,h,_,j,rfl,rfl,rfl⟩

namespace Trials
open Dogma.Overdue.Compound.Trials (both personal first)
def three (n : Nat) := [{first with interestPaid:=n},first,first]
def stateOf (c a : Bool) (n : Nat) := read c a (three n)
def figures (s : Ledger) :=
  (s.balance.earned,due s,credited s,waiting s,s.outside)

theorem differences :
    figures (stateOf true true 20)=(30,10,20,0,0) ∧
    figures (stateOf true false 20)=(31,21,10,0,10) ∧
    stateOf true false 10=stateOf true true 10 ∧
    figures (stateOf false false 20)=(30,20,10,0,10) ∧
    figures (read true false [{first with mature:=false,interestPaid:=20}])=(10,0,0,0,20) ∧
    figures (read true true [{first with mature:=false,interestPaid:=20}])=(10,0,0,20,0) ∧
    options both .unknown (three 20)=[(true,false,stateOf true false 20),(true,true,stateOf true true 20)] ∧
    options personal .yes (three 20)=[(false,true,stateOf false true 20)] ∧
    options both .conflict (three 20)=[] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Overdue.Compound.Credit
