import Dogma.PledgeSharp
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Pieces
open Competition
structure Part where
  code : Key
  pledge : Pledge
  value : Nat
  deriving DecidableEq, Repr

def next (r : Rights) (x : Award) : Rights :=
  ⟨r.original-x.old,r.successor-x.fresh⟩
def walk : Rights → List Part → List Award
  | _,[] => []
  | r,p::ps => first r p.value::walk (next r (first r p.value)) ps
def value : List Part → Nat
  | [] => 0
  | p::ps => p.value+value ps
def amounts : List Award → Award
  | [] => ⟨0,0⟩
  | x::xs => ⟨x.old+(amounts xs).old,x.fresh+(amounts xs).fresh⟩

inductive Steps : Rights → List Part → List Award → Prop
  | nil (r) : Steps r [] []
  | add {r p ps x xs} (atP : x ∈ Rank.field .openChoice .pledge r p.value)
      (rest : Steps (next r x) ps xs) : Steps r (p::ps) (x::xs)

theorem exactSteps (r ps xs) : walk r ps=xs ↔ Steps r ps xs := by
  constructor
  · rintro rfl
    induction ps generalizing r with
    | nil => exact .nil _
    | cons p ps ih => exact .add ((Rank.pledge ..).mpr rfl) (ih _)
  intro h
  induction h with
  | nil => rfl
  | add atP _ ih => rw [walk,(Rank.pledge ..).mp atP,ih]

theorem collected (r ps) : amounts (walk r ps)=first r (value ps) := by
  induction ps generalizing r with
  | nil => simp [amounts,walk,value,first]
  | cons p ps ih =>
    simp only [walk,value,amounts,ih,first,next,Award.mk.injEq]
    omega

def rights (z : Result) : Rights := ⟨z.held,z.successor.units⟩
def inspect (b : Case) (g : Scope) (ps : List Part) : Option (List Award) := do
  let z ← titleOf b
  if verdict b g=.resolved ∧ g.maximum=z.held+z.successor.units ∧
      ps≠[] ∧ EventKeys.distinct (ps.map Part.code)=true ∧
      ps.all (fun p => p.pledge==g.lien)=true then some (walk (rights z) ps)
  else none

theorem qualified (b g ps xs) : inspect b g ps=some xs ↔
    ∃ z, titleOf b=some z ∧ (∃ r, r ∈ quotes b g .allClaims (value ps)) ∧
      g.maximum=z.held+z.successor.units ∧ ps≠[] ∧ EventKeys.Unique (ps.map Part.code) ∧
      (∀ p∈ps, p.pledge=g.lien) ∧ Steps (rights z) ps xs := by
  cases k : titleOf b <;>
    simp [inspect,k,accepts b g .allClaims (value ps),EventKeys.distinct_iff,
      List.all_eq_true,exactSteps,and_assoc]

theorem same (b g ps xs) (ok : inspect b g ps=some xs) (a)
    (one : a ∈ quotes b g .allClaims (value ps)) :
    amounts xs=⟨a.toOld,a.toNew⟩ ∧
    (amounts xs).old+(amounts xs).fresh+a.unused=value ps := by
  obtain ⟨z,k,_,full,_,_,_,s⟩ := (qualified ..).mp ok
  obtain ⟨w,t,_,_,j,v⟩ := (quoted ..).mp one
  have e := Option.some.inj (k.symm.trans t)
  subst w
  obtain ⟨old,fresh⟩ := fullValue _ _ _ _ _ j v full
  have eq : amounts xs=⟨a.toOld,a.toNew⟩ := by
    rw [←(exactSteps ..).mpr s,collected,old,fresh]
    simp [first,rights,Nat.min_comm]
  exact ⟨eq,by rw [eq];exact v.2.2.1⟩

theorem sameValue (b g ps qs xs ys) (p : inspect b g ps=some xs)
    (q : inspect b g qs=some ys) (eq : value ps=value qs) : amounts xs=amounts ys := by
  obtain ⟨_,_,⟨a,ok⟩,_⟩ := (qualified ..).mp p
  exact (same _ _ _ _ p _ ok).1.trans (same _ _ _ _ q a (eq ▸ ok)).1.symm
end Dogma.Personal.Transfer.Collateral.Pieces
