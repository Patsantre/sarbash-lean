import Dogma.PaymentTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral



structure Scope where
  lien : Pledge
  maximum : Nat
  assigned : Option Nat
  deriving Repr, DecidableEq

structure Interest where
  old : Nat
  fresh : Nat
  deriving Repr, DecidableEq

def applies (z : Result) (g : Scope) :=
  z.terms.security==some g.lien.id && z.successor.key==g.lien.secured &&
  decide (g.maximum ≤ z.held+z.successor.units)

def choose (g : Scope) (x : Nat) := g.assigned.isNone || g.assigned==some x

def interests (z : Result) (g : Scope) : List Interest :=
  if applies z g then
    ((band (z.held+z.successor.units) g.maximum z.successor.units).filter (choose g)).map
      (fun x => ⟨g.maximum-x,x⟩)
  else []

def Covered (z : Result) (g : Scope) (a : Interest) :=
  z.terms.security=some g.lien.id ∧ z.successor.key=g.lien.secured ∧
  a.old≤z.held ∧ a.fresh≤z.successor.units ∧ a.old+a.fresh=g.maximum ∧
  (∀ x, g.assigned=some x → x=a.fresh)

theorem choose_iff (g x) : choose g x=true ↔ ∀ n, g.assigned=some n → n=x := by
  cases h : g.assigned <;> simp [choose,h]

theorem extent_iff (z g a) : a ∈ interests z g ↔ Covered z g a := by
  obtain ⟨o,p⟩ := a
  simp only [interests,Covered]
  split
  · rename_i q
    simp only [applies,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at q
    simp only [List.mem_map,List.mem_filter,band_iff _ _ _ _ q.2,choose_iff,Interest.mk.injEq]
    constructor
    · rintro ⟨_,⟨⟨lo,hi⟩,fixed⟩,e,rfl⟩
      exact ⟨q.1.1,q.1.2,by omega,by omega,by omega,fixed⟩
    rintro ⟨_,_,u,v,w,y⟩
    exact ⟨p,⟨⟨by omega,by omega⟩,y⟩,by omega,rfl⟩
  · rename_i q
    constructor
    · simp
    rintro ⟨c,d,u,v,w,_⟩
    exact False.elim (q (by simp [applies,c,d]; omega))

theorem possible (z g) :
    (∃ a, a ∈ interests z g) ↔
    z.terms.security=some g.lien.id ∧ z.successor.key=g.lien.secured ∧
    g.maximum≤z.held+z.successor.units ∧
    (∀ n, g.assigned=some n → g.maximum-z.held≤n ∧ n≤min g.maximum z.successor.units) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨i,j,s,t,k,q⟩ := (extent_iff ..).mp h
    exact ⟨i,j,by omega,fun n p => by rw [q _ p]; omega⟩
  rintro ⟨i,j,k,q⟩
  cases h : g.assigned with
  | none =>
    refine ⟨⟨min z.held g.maximum,g.maximum-z.held⟩,(extent_iff ..).mpr ?_⟩
    simp [Covered,h,i,j]
    omega
  | some n =>
    have p := q _ h
    refine ⟨⟨g.maximum-n,n⟩,(extent_iff ..).mpr ?_⟩
    simp [Covered,h,i,j]; omega

theorem fullCover (z g a) (h : a ∈ interests z g)
    (whole : g.maximum=z.held+z.successor.units) :
    a.old=z.held ∧ a.fresh=z.successor.units ∧ a.fresh=securedAmount z g.lien := by
  obtain ⟨i,j,s,t,k,_⟩ := (extent_iff ..).mp h
  simp [securedAmount,i,j];omega

theorem fullyPaid (z g a) (h : a ∈ interests z g) (whole : z.held=0) :
    a.old=0 ∧ a.fresh=g.maximum := by
  obtain ⟨_,_,s,_,k,_⟩ := (extent_iff ..).mp h
  omega



theorem arithmeticOnly (z g p) :
    interests z {g with lien:={g.lien with provider:=p}}=interests z g := rfl

end Dogma.Personal.Transfer.Collateral
