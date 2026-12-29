import Dogma.PledgeClock
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage

abbrev Net := Obligations.Surety.Collateral



def Ahead (v : Test) (z : Result) (c : Net) (r : Sale) :=
  c.aheadOfSurety=(if v=.allClaims then z.held else r.interest.old) ∨
    (c.netSaleProceeds=0 ∧ c.aheadOfSurety=0)
instance (v z c r) : Decidable (Ahead v z c r) := by unfold Ahead;infer_instance

theorem estimate (v z g) (c : Net) (r : Sale) (a : Ahead v z c r)
    (e : Covered z g r.interest) (y : Feasible v z c.netSaleProceeds r) :
    r.toNew≤c.recoverable z.successor.units ∧
    (g.maximum=z.held+z.successor.units → r.toNew=c.recoverable z.successor.units) := by
  obtain ⟨_,_,l,h,q,_⟩ := e
  have t := congrArg Sale.toNew ((distribution ..).mpr y)
  simp only [distribute] at t
  unfold Obligations.Surety.Collateral.recoverable
  unfold Ahead at a
  cases v <;> simp at t a
  all_goals (repeat' split at t) <;> omega

def Loss (g h : Scope) (x : Lost.Link) :=
  0<g.maximum ∧ g.lien=h.lien ∧
  match x.event with
  | .ended => h.maximum=0 ∧ x.now.netSaleProceeds=0
  | .releasedPart => 0<h.maximum ∧ h.maximum<g.maximum
  | .lease | .market => h.maximum=g.maximum
instance (g h x) : Decidable (Loss g h x) := by
  unfold Loss;cases x.event <;> infer_instance



def Together (r s : Sale) :=
  s.interest.old≤r.interest.old ∧ s.interest.fresh≤r.interest.fresh
instance (r s) : Decidable (Together r s) := by unfold Together;infer_instance

structure Input where
  data : Inheritance.FileData
  offer : Option Offer
  file : Case
  old : Scope
  now : Scope
  facts : Lost.Link

def fits (w : From) (i : Input) :=
  admission i.facts.starts i.file i.data i.offer=true ∧ Same w i.file i.data i.old i.facts ∧
    Loss i.old i.now i.facts
instance (w i) : Decidable (fits w i) := by unfold fits;infer_instance

def available (i : Input) (v : Test) (initial : Bool) :=
  quotes i.file (if initial then i.old else i.now) v
    (if initial then i.facts.old else i.facts.now).netSaleProceeds

def pairs (w : From) (i : Input) (v : Test) : List (Sale × Sale) :=
  match titleOf i.file with
  | none => []
  | some _ =>
    if fits w i then
      (available i v true).bind fun r =>
        ((available i v false).filter fun s => decide (Together r s)).map (fun s => (r,s))
    else []

def Paired (w : From) (i : Input) (v : Test) (z : Result) (r s : Sale) :=
  fits w i ∧ titleOf i.file=some z ∧
  clause i.file .security=some true ∧ other i.file i.old=true ∧ other i.file i.now=true ∧
  Covered z i.old r.interest ∧ Feasible v z i.facts.old.netSaleProceeds r ∧
  Covered z i.now s.interest ∧ Feasible v z i.facts.now.netSaleProceeds s ∧
  Together r s

theorem pairs_iff (w i v r s) :
    (r,s) ∈ pairs w i v ↔ ∃ z, Paired w i v z r s := by
  cases h : titleOf i.file with
  | none => simp [pairs,h,Paired]
  | some z =>
    by_cases ok : fits w i
    · simp only [pairs,h,if_pos ok,Joint.collect,List.mem_map,List.mem_filter,
        decide_eq_true_eq,Prod.mk.injEq]
      constructor
      · rintro ⟨r1,a,s1,⟨b,f⟩,rfl,rfl⟩
        obtain ⟨t,u,k,j,c,p⟩ := (quoted i.file i.old v i.facts.old.netSaleProceeds r1).mp a
        obtain ⟨y,d,_,l,e,q⟩ := (quoted i.file i.now v i.facts.now.netSaleProceeds s1).mp b
        rw [h] at u d
        cases u;cases d
        exact ⟨z,ok,h,k,j,l,c,p,e,q,f⟩
      · rintro ⟨a,_,e,k,j,l,c,p,m,q,f⟩
        rw [h] at e;cases e
        exact ⟨r,(quoted ..).mpr ⟨z,h,k,j,c,p⟩,s,
          ⟨(quoted ..).mpr ⟨z,h,k,l,m,q⟩,f⟩,rfl,rfl⟩
    · simp [pairs,h,ok,Paired]
end Dogma.Personal.Transfer.Collateral.Damage
