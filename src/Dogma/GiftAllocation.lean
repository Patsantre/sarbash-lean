import Dogma.GiftProposalAmount





set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Repeat.GiftProposal.Partition





def Feasible (expense filed lawful paid due : Nat) : Prop :=
  ∃ shared outside other : Nat,
    shared+paid+due=filed ∧ shared+outside=lawful ∧
    shared+paid+due+outside+other=expense

structure Span where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def interval (e f h b : Nat) : Option Span :=
  if f≤e ∧ h≤e ∧ b≤min f (e-h) then some ⟨f-h-b,min f (e-h)-b⟩
  else none

theorem feasible_iff (e f h b r) :
    Feasible e f h b r ↔ f≤e ∧ h≤e ∧ b+r≤min f (e-h) ∧ f≤h+b+r := by
  constructor
  · rintro ⟨u,v,w,i,j,k⟩
    omega
  rintro ⟨_,j,k,u⟩
  exact ⟨f-(b+r),h-(f-(b+r)),e-(h+b+r),by omega,by omega,by omega⟩

theorem exact_iff (e f h b r) :
    Feasible e f h b r ↔ ∃ s, interval e f h b=some s ∧ s.low≤r ∧ r≤s.high := by
  rw [feasible_iff]
  unfold interval
  generalize min f (e-h)=z
  split
  · simp only [Option.some.injEq]
    constructor
    · intro h
      exact ⟨_,rfl,by dsimp; omega,by dsimp; omega⟩
    rintro ⟨_,rfl,h1,h2⟩
    dsimp at h1 h2
    omega
  simp
  omega

theorem member (e f h b s r) (p : interval e f h b=some s) :
    Feasible e f h b r ↔ s.low≤r ∧ r≤s.high := by
  simp [exact_iff,p]

theorem ends (e f h b s) (p : interval e f h b=some s) :
    Feasible e f h b s.low ∧ Feasible e f h b s.high ∧
    b+s.high=min f (e-h) ∧ s.low=f-h-b := by
  rw [member _ _ _ _ _ _ p,member _ _ _ _ _ _ p]
  unfold interval at p
  split at p
  · cases p
    dsimp
    omega
  contradiction

theorem select_iff (e f h b s) :
    interval e f h b=some s ↔ Feasible e f h b s.low ∧ Feasible e f h b s.high ∧
      ∀ r, Feasible e f h b r → s.low≤r ∧ r≤s.high := by
  constructor
  · intro p
    exact ⟨(ends _ _ _ _ _ p).1,(ends _ _ _ _ _ p).2.1,
      fun r => (member _ _ _ _ _ _ p).mp⟩
  rintro ⟨l,u,k⟩
  obtain ⟨y,p,a,_⟩ := (exact_iff ..).mp l
  obtain ⟨yl,yh,_⟩ := ends _ _ _ _ _ p
  have c := (member _ _ _ _ _ _ p).mp u
  have j := k _ yl
  have d := k _ yh
  have eq : y=s := by
    cases y
    cases s
    simp only [Span.mk.injEq]
    simp only at a c j d
    omega
  exact eq ▸ p

theorem impossible (e f h b) :
    interval e f h b=none ↔ ¬∃ r, Feasible e f h b r := by
  cases eq : interval e f h b with
  | none => simp [exact_iff,eq]
  | some s => simp [show ∃ r, Feasible e f h b r from ⟨_,(ends _ _ _ _ _ eq).1⟩]

theorem allFiled (e h b r) :
    Feasible e e h b r ↔ h+b+r=e := by
  rw [feasible_iff]
  omega

theorem disjoint (e f h b r) :
    (∃ outside other, 0+b+r=f ∧ 0+outside=h ∧ 0+b+r+outside+other=e) ↔
      b+r=f ∧ f+h≤e := by
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  rintro ⟨_,_⟩
  exact ⟨h,e-(f+h),by omega,by omega,by omega⟩

end Dogma.Repeat.GiftProposal.Partition
