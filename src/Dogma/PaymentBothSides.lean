import Dogma.PaymentFunded



set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain.Money.Funded

structure Both where
  giver : Negotiation
  proceeds : Option Nat
  concessionCost : Option Nat
  deriving DecidableEq, Repr

def figures (x : Both) (fee : Nat) : Option (Int × Int) := do
  let a ← beforeFee x.giver
  let d ← difference x.giver
  let g ← x.proceeds
  let c ← x.concessionCost
  return (a + fee, (g : Int) - c - d - fee)

def Assessment (x : Both) (fee : Nat) (a b : Int) :=
  Balance x.giver (a-fee) ∧
    ∃ p g c, x.giver.prices=some p ∧ x.proceeds=some g ∧ x.concessionCost=some c ∧
      (g : Int)+p.agreed=c+(p.reference : Int)+fee+b

theorem valuation (x fee a b) :
    figures x fee=some (a,b) ↔ Assessment x fee a b := by
  unfold figures Assessment
  simp only [bind,Option.bind_eq_some,pure,Option.some.injEq,Prod.mk.injEq,difference_iff]
  constructor
  · rintro ⟨s,h,d,⟨p,u,m⟩,g,v,c,w,e,q⟩
    have t : a-(fee : Int)=s := by omega
    exact ⟨(before_iff ..).mp (by rwa [t]),p,g,c,u,v,w,by omega⟩
  · rintro ⟨h,p,g,c,u,v,w,e⟩
    exact ⟨_,(before_iff ..).mpr h,(p.reference : Int)-p.agreed,⟨p,u,by omega⟩,
      g,v,c,w,by omega,by omega⟩

def Fair (x : Both) (fee : Nat) :=
  ∃ a b, Assessment x fee a b ∧ 0≤a ∧ 0≤b

theorem shift {x a b} (h : figures x 0=some (a,b)) (fee) :
    figures x fee=some (a+fee,b-fee) := by
  obtain ⟨u,p,g,c,r,s,t,w⟩ := (valuation ..).mp h
  apply (valuation ..).mpr
  exact ⟨by simpa using u,p,g,c,r,s,t,by omega⟩

theorem natural (u : Int) (n : Nat) : u.toNat ≤ n ↔ u ≤ (n:Int) := by
  by_cases h : 0≤u
  · have e:=Int.toNat_of_nonneg h
    omega
  have hn : u.toNat=0 := by
    cases u with
    | ofNat n => exact False.elim (h (Int.ofNat_nonneg _))
    | negSucc n => rfl
  omega

theorem range {x a b} (h : figures x 0=some (a,b)) (fee) :
    Fair x fee ↔ (-a).toNat≤fee ∧ (fee : Int)≤b := by
  rw [natural]
  have j := shift h fee
  constructor
  · rintro ⟨s,t,w,l,r⟩
    rw [←valuation,j] at w
    cases w
    omega
  · intro k
    exact ⟨_,_,(valuation ..).mp j,by omega,by omega⟩

def smallest (x : Both) : Option Nat := do
  let (a,b) ← figures x 0
  let q := (-a).toNat
  if (q : Int)≤b then some q else none

theorem least (x n) :
    smallest x=some n ↔ Fair x n ∧ ∀ m, Fair x m → n≤m := by
  cases h : figures x 0 with
  | none =>
    have no (i) : ¬Fair x i := by
      rintro ⟨a,b,w,_⟩
      obtain ⟨u,p,g,c,r,s,t,e⟩ := w
      have k : figures x 0 = some (a-(i:Int),b+i) :=
        (valuation ..).mpr ⟨by simpa using u,p,g,c,r,s,t,by omega⟩
      rw [h] at k
      contradiction
    simp [smallest,h,no]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [smallest,h,bind,Option.some_bind,range h]
    split
    · constructor
      · intro k
        cases k
        exact ⟨⟨Nat.le_refl _,by assumption⟩,fun _ j => j.1⟩
      · rintro ⟨⟨u,_⟩,m⟩
        rw [Option.some.injEq]
        exact Nat.le_antisymm u (m _ ⟨Nat.le_refl _,by assumption⟩)
    · simp
      omega

theorem common {x a b} (h : figures x 0=some (a,b)) :
    (∃ n, Fair x n) ↔ 0≤b ∧ 0≤a+b := by
  constructor
  · rintro ⟨n,r⟩
    have p := (range h n).mp r
    rw [natural] at p
    omega
  · intro k
    refine ⟨b.toNat,(range h _).mpr ?_⟩
    rw [natural,Int.toNat_of_nonneg k.1]
    omega

theorem quoted {x xs t} {b : Both} {r n} (ok : Money.report x xs t b.giver=some r)
    (z : zero x t=some 0) (h : figures b 0=some n) :
    r.income.charge=some 0 ∧ r.beforeUseFee=some n.1 ∧ r.afterUseFee=some n.1 := by
  obtain ⟨a,c⟩ := n
  have k := (valuation ..).mp h
  have g := (noFee z).2.2.2 xs b.giver r ok
  have f := ((Money.full ..).mp ok).2.2.2.2.2.2.2
  exact ⟨g,(f.1 _).mpr (by simpa using k.1),(f.2 _).mpr ⟨0,g,k.1⟩⟩
end Dogma.Reserve.PaymentBargain.Money.Funded
