import Dogma.RequiredDelivery



set_option autoImplicit false
namespace Dogma.SingleConform.Instruction.NoAddress
open Standard Standard.Conform Quality

def possible (o : Order) (a b : Moment) :=
  o.atPlace.isEmpty && o.claim.debtor != o.claim.creditor && basic o (lower a b)

def Fill (v : Fallback) (o : Order) (a b : Moment) (rs : List Rule) (e : Event) :=
  o.atPlace = [] ∧ o.claim.debtor ≠ o.claim.creditor ∧
    StandardAct v {o with atPlace:=rs} a b e

def Necessary (v : Fallback) (o : Order) (a b : Moment) (p : Event → Prop) :=
  (∃ rs e, Fill v o a b rs e) ∧ ∀ rs e, Fill v o a b rs e → p e

theorem address_iff (v : Fallback) (n k) :
    Site v [⟨.term,n⟩] k ↔ n = k := by simp [Site,Primary]

theorem there (v o a b) (h : possible o a b = true) (t : Moment) (n : Nat)
    (l : (lower a b).through t = true) (r : t.through o.due = true) :
    Fill v o a b [⟨.term,n⟩] (proposed o t n) := by
  have nil (xs : List Rule) : xs.isEmpty = true ↔ xs = [] := by cases xs <;> simp [List.isEmpty]
  simp only [possible,basic,Bool.and_eq_true,nil,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨u,p⟩,⟨k,z⟩,_⟩ := h
  obtain ⟨op,first⟩ := (lower_iff ..).mp l
  exact ⟨u,p,⟨rfl,rfl,⟨rfl,rfl,k,rfl,rfl⟩,z⟩,rfl,op,first,r,(address_iff ..).mpr rfl⟩

theorem possible_iff (v o a b) : possible o a b = true ↔ ∃ rs e, Fill v o a b rs e := by
  constructor
  · intro h
    have hi : (lower a b).through o.due = true :=
      (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).2 |>.2
    exact ⟨_,_,there v o a b h o.due 0 hi (by simp [Moment.through])⟩
  · rintro ⟨rs,e,h,d,m⟩
    have z := (SingleConform.possible_iff v {o with atPlace:=rs} (lower a b)).mp
      ⟨e,(standard_iff ..).mpr m⟩
    have w : basic o (lower a b) = true := z.1
    simp [possible,h,d,w,List.isEmpty]

structure Fixed where
  parties : Demand
  first : Moment
  due : Moment
  deriving DecidableEq, Repr

def known (o : Order) (a b : Moment) : Option Fixed :=
  if possible o a b then some ⟨o.claim.answer,lower a b,o.due⟩ else none

theorem known_iff (v o a b x) : known o a b = some x ↔
    (∃ rs e, Fill v o a b rs e) ∧ x.parties = o.claim.answer ∧
    x.first = lower a b ∧ x.due = o.due := by
  rw [← possible_iff]
  cases x
  cases h : possible o a b <;> simp [known,h,eq_comm (a:=o.claim.answer),eq_comm (a:=lower a b),eq_comm (a:=o.due)]

theorem deadline (v o a b t) :
    Necessary v o a b (fun e => e.act.time.through t = true) ↔
      possible o a b = true ∧ o.due.through t = true := by
  unfold Necessary
  rw [← possible_iff]
  apply and_congr_right
  intro h
  constructor
  · intro must
    have hi : (lower a b).through o.due = true :=
      (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).2 |>.2
    exact must _ _ (there v o a b h o.due 0 hi (by simp [Moment.through]))
  · rintro m rs e ⟨_,_,_,_,_,_,x,_⟩
    change e.act.time.through o.due = true at x
    rw [Moment.through_iff] at x m ⊢
    omega

theorem noFixedSite (v o a b n) : ¬ Necessary v o a b (fun e => e.place = n) := by
  rintro ⟨ok,must⟩
  have h := (possible_iff ..).mpr ok
  have hi : (lower a b).through o.due = true :=
    (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).2 |>.2
  have bad : n+1 = n := must _ _ (there v o a b h o.due (n+1) hi (by simp [Moment.through]))
  omega

theorem subject (v o a b) : Necessary v o a b
    (fun e => Qualifies o.claim e.act ∧ e.act.what.units = o.claim.units) ↔
      possible o a b = true := by
  unfold Necessary
  rw [← possible_iff]
  exact ⟨And.left,fun h => ⟨h,fun _ _ g => ⟨g.2.2.1,g.2.2.2.1⟩⟩⟩


def candidate (o : Order) (a b : Moment) (e : Event) :=
  possible o a b && o.claim.direct e.act && e.act.what.units == o.claim.units &&
    (lower a b).through e.act.time && e.act.time.through o.due

theorem candidate_iff (v o a b e) : candidate o a b e = true ↔ ∃ rs, Fill v o a b rs e := by
  simp only [candidate,Bool.and_eq_true,beq_iff_eq,direct_iff,lower_iff]
  constructor
  · rintro ⟨⟨⟨⟨h,q⟩,k⟩,l,r⟩,u⟩
    obtain ⟨_,_,g,s,_⟩ := (possible_iff v o a b).mp h
    exact ⟨[⟨.term,e.place⟩],g,s,q,k,l,r,u,(address_iff ..).mpr rfl⟩
  · rintro ⟨rs,m⟩
    obtain ⟨q,k,l,r,u,_⟩ := m.2.2
    exact ⟨⟨⟨⟨(possible_iff ..).mpr ⟨_,_,m⟩,q⟩,k⟩,l,r⟩,u⟩

end Dogma.SingleConform.Instruction.NoAddress
