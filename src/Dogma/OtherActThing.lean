import Dogma.OtherAct
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.PartnerDeal.OtherAct
open Secondary Secondary.Means.Instant
theorem sizes {ver b d x} (v : Bound ver b d x) :
    0 < d.what.body.quantity ∧ window x d ≤ x.h.request.what.amount ∧
    x.h.request.what.amount ≤ opening b x d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,_,_,_,_,reply,le,_⟩ := v.2.2.2.2
  refine ⟨pos,?_,le⟩
  unfold window schedule
  split
  · exact Nat.le_refl _
  unfold denied
  cases h : (seen x d).answer with
  | none => exact Nat.zero_le _
  | some r =>
    have lim := ((valid_iff ..).mp (reply r h)).2.2.2.2.2.1
    change (if _ then r.what.refused else 0) ≤ _
    split
    · exact lim
    · exact Nat.zero_le _

theorem sequence {ver b d x} (v : Bound ver b d x) :
    d.what.body.quantity ≤ window x d ↔
    d.what.body.quantity ≤ x.h.request.what.amount ∧ Trigger x d d.what.body.quantity := by
  have s := sizes v
  have f (m : d.what.body.quantity ≤ x.h.request.what.amount) :
      d.what.body.quantity ≤ window x d ↔ Trigger x d d.what.body.quantity :=
    schedule_iff .receipt (seen x d) d.time _ m s.1
  exact ⟨fun h => let m := Nat.le_trans h s.2.1; ⟨m,(f m).mp h⟩,
    fun h => (f h.1).mpr h.2⟩

def transfer (ver : Version) (v : Division) (b : Book) (d : Writ) : Option Bool := do
  let x ← select ver b d
  if whole v b d x then
    some (decide (0 < window x d) && (rows b x.a d.time).isEmpty)
  else none

theorem transfer_iff (ver v b d q) : transfer ver v b d=some q ↔
    ∃ x, Bound ver b d x ∧ Single v b d x ∧
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
  have step (x : Case) (u : Bound ver b d x) (s : Single v b d x) :
      (decide (0 < window x d) && (rows b x.a d.time).isEmpty)=q ↔
      (q=true ↔ Trigger x d 1 ∧ rows b x.a d.time=[]) := by
    have eq := sequence u
    rw [s.2.2.2.2.2.1,(exactObject u s).2.1] at eq
    have free : (rows b x.a d.time).isEmpty=true ↔ rows b x.a d.time=[] := by
      cases rows b x.a d.time <;> simp [List.isEmpty]
    rw [eq_comm,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,free]
    have a : 0 < window x d ↔ Trigger x d 1 := by simpa using eq
    rw [a]
  simp only [transfer,bind,Option.bind_eq_some,selected]
  apply exists_congr
  intro x
  apply and_congr_right
  intro u
  cases k : whole v b d x with
  | false => simp [←indivisible,k]
  | true =>
    have s := (indivisible ..).mp k
    simp only [if_true,Option.some.injEq,step x u s,and_iff_right s]

theorem delivered {ver v b d x} (ok : Bound ver b d x) (h : Single v b d x)
    (got : ∃ e, e ∈ rows b x.a d.time) : transfer ver v b d=some false := by
  obtain ⟨e,m⟩ := got
  refine (transfer_iff ..).mpr ⟨x,ok,h,?_⟩
  have ne : rows b x.a d.time ≠ [] := by intro t; rw [t] at m; cases m
  simp [ne]


theorem old (v b d) : transfer .summary v b d=PartnerDeal.transfer v b d := by rfl

theorem filter_iff (b d x) :
    Bound .summary b d x ↔ Bound .citation b d x ∧
    (x.g.link.basis=.statute ∨ x.g.link.basis=.contract) := by
  constructor
  · rintro ⟨h,g,l,t,a,c,e,f,k,w,z⟩
    have y : x.g.link.basis=.statute ∨ x.g.link.basis=.contract := by simpa [Includes] using w
    exact ⟨⟨h,g,l,t,a,c,e,f,k,by simp [Includes];exact y.imp_right Or.inl,z⟩,y⟩
  · rintro ⟨⟨h,g,l,t,a,c,e,f,k,_,z⟩,y⟩
    exact ⟨h,g,l,t,a,c,e,f,k,by simpa [Includes] using y,z⟩

theorem extendsOld {v b d q} (p : PartnerDeal.transfer v b d=some q) :
    transfer .citation v b d=some q := by
  rw [←old] at p
  obtain ⟨x,u,z⟩ := (transfer_iff ..).mp p
  exact (transfer_iff ..).mpr ⟨x,((filter_iff ..).mp u).1,z⟩

theorem gap {v b d q x} (ok : Bound .citation b d x)
    (h : transfer .citation v b d=some q) :
    PartnerDeal.transfer v b d=none ↔
      x.g.link.basis=.regulation ∨ x.g.link.basis=.clause := by
  have allowed : Includes .citation x.g.link.basis :=
    ok.2.2.2.2.2.2.2.2.2.1
  obtain ⟨y,g,l⟩ := (transfer_iff ..).mp h
  have eq := (selected ..).mpr ok
  have other := (selected ..).mpr g
  cases Option.some.inj (eq.symm.trans other)
  constructor
  · intro lost
    by_cases u : x.g.link.basis=.statute ∨ x.g.link.basis=.contract
    · have back := (transfer_iff .summary v b d q).mpr ⟨x,(filter_iff ..).mpr ⟨ok,u⟩,l⟩
      rw [old,lost] at back
      contradiction
    rcases allowed with a|a|⟨_,a⟩
    · exact (u (.inl a)).elim
    · exact (u (.inr a)).elim
    · exact a
  intro w
  rw [←old]
  cases z : transfer .summary v b d with
  | none => rfl
  | some p =>
    obtain ⟨j,k,_⟩ := (transfer_iff ..).mp z
    obtain ⟨e,r⟩ := (filter_iff ..).mp k
    have same := Option.some.inj (eq.symm.trans ((selected ..).mpr e))
    subst j
    rcases w with u|u <;> simp [u] at r

end Dogma.PartnerDeal.OtherAct
