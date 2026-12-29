import Dogma.PoolOrder



set_option autoImplicit false
namespace Dogma.CreditSafeguard
open Competition

structure Bid where
  opens : Moment
  price : Nat
  deriving Repr, DecidableEq


structure Market where
  deal : Deal
  asset : Key
  close : Moment
  bids : List Bid
  deriving Repr, DecidableEq

def best (t : Moment) : List Bid → Nat
  | [] => 0
  | b :: bs =>
    if b.opens.through t then max b.price (best t bs) else best t bs


def Backs (bs : List Bid) (t : Moment) (n : Nat) : Prop :=
  ∃ b ∈ bs, b.opens.through t = true ∧ n ≤ b.price

theorem backs_iff (bs : List Bid) (t : Moment) (n : Nat) (hn : 0 < n) :
    Backs bs t n ↔ n ≤ best t bs := by
  induction bs with
  | nil => simp [Backs, best, Nat.ne_of_gt hn]
  | cons b bs ih =>
    have parts : Backs (b :: bs) t n ↔
        (b.opens.through t = true ∧ n ≤ b.price) ∨ Backs bs t n := by
      constructor
      · rintro ⟨a, m, h, p⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl ⟨h,p⟩
        · exact .inr ⟨a,m,h,p⟩
      · rintro (⟨h,p⟩ | ⟨a,m,h,p⟩)
        · exact ⟨b, List.mem_cons.mpr (.inl rfl),h,p⟩
        · exact ⟨a, List.mem_cons.mpr (.inr m),h,p⟩
    rw [parts, ih, best]
    cases b.opens.through t <;> simp <;> omega

theorem positive_iff (bs : List Bid) (t : Moment) :
    0 < best t bs ↔ ∃ b ∈ bs, b.opens.through t = true ∧ 0 < b.price :=
  (backs_iff bs t 1 (by decide)).symm

theorem best_mono (bs : List Bid) {t u : Moment} (h : t.through u = true) :
    best t bs ≤ best u bs := by
  by_cases p : 0 < best t bs
  · obtain ⟨b,m,g,e⟩ := (backs_iff bs t _ p).mpr (Nat.le_refl _)
    apply (backs_iff bs u _ p).mp
    refine ⟨b,m,?_,e⟩
    simp only [Moment.through_iff] at h g ⊢
    omega
  · omega


def Top (bs : List Bid) (t : Moment) (x : Nat) :=
  0 < x ∧ (∃ b ∈ bs, b.opens.through t = true ∧ b.price = x) ∧
    ∀ b ∈ bs, b.opens.through t = true → b.price ≤ x

theorem top_iff (bs t x) :
    Top bs t x ↔ 0 < best t bs ∧ x = best t bs := by
  constructor
  · rintro ⟨p,⟨b,m,h,rfl⟩,maximal⟩
    have low := (backs_iff bs t _ p).mp ⟨b,m,h,Nat.le_refl _⟩
    have pos := Nat.lt_of_lt_of_le p low
    obtain ⟨a,ma,ha,le⟩ := (backs_iff bs t _ pos).mpr (Nat.le_refl _)
    exact ⟨pos, Nat.le_antisymm low (Nat.le_trans le (maximal a ma ha))⟩
  · rintro ⟨p,rfl⟩
    have maximal : ∀ a ∈ bs, a.opens.through t = true → a.price ≤ best t bs := by
      intro a ma ha
      by_cases z : 0 < a.price
      · exact (backs_iff bs t _ z).mp ⟨a,ma,ha,Nat.le_refl _⟩
      · omega
    obtain ⟨b,m,h,le⟩ := (backs_iff bs t _ p).mpr (Nat.le_refl _)
    exact ⟨p,⟨b,m,h,Nat.le_antisymm (maximal b m h) le⟩,maximal⟩

structure Sale where
  price : Nat
  pool : Nat
  awards : Both
  deriving Repr, DecidableEq

def Sale.collected (s : Sale) := s.awards.security.old + s.awards.money.old



def sell (r : Rights) (cap funds : Nat) (bs : List Bid) (t : Moment) : Sale :=
  let price := best t bs
  let pool := min cap price
  ⟨price,pool,Pools.guaranteeFirst r true pool funds⟩

def Distribution (r : Rights) (cap funds : Nat) (bs : List Bid) (t : Moment) (s : Sale) :=
  Top bs t s.price ∧ s.pool ≤ cap ∧ s.pool ≤ s.price ∧
    (s.pool = cap ∨ s.pool = s.price) ∧ Fits .originalFirst r true s.pool funds s.awards

theorem distribution_iff (r cap funds bs t s) :
    Distribution r cap funds bs t s ↔ 0 < best t bs ∧ s = sell r cap funds bs t := by
  rw [Distribution, top_iff, ← both_iff, Pools.canonical]
  constructor
  · rintro ⟨⟨pos,h⟩,a,b,c,d⟩
    have g : s.pool = min cap (best t bs) := by omega
    rw [g] at d
    cases s
    simp only [sell,Sale.mk.injEq]
    exact ⟨pos,h,g,d⟩
  · rintro ⟨pos,rfl⟩
    exact ⟨⟨pos,rfl⟩,Nat.min_le_left _ _,Nat.min_le_right _ _,
      by change min cap (best t bs) = cap ∨ min cap (best t bs) = best t bs; omega,rfl⟩

theorem collected_eq (r cap funds bs t) :
    (sell r cap funds bs t).collected = min r.original (min cap (best t bs) + funds) :=
  (Pools.original r true (min cap (best t bs)) funds).1



def Reach (r : Rights) (cap funds : Nat) (bs : List Bid) (t : Moment) (n : Nat) :=
  n ≤ r.original ∧ n ≤ cap + funds ∧
    ∃ b ∈ bs, b.opens.through t = true ∧ n ≤ b.price + funds

theorem reach_iff (r cap funds bs t n) (pos : 0 < best t bs) :
    Reach r cap funds bs t n ↔ n ≤ (sell r cap funds bs t).collected := by
  rw [collected_eq]
  obtain ⟨_,⟨a,ma,ha,eq⟩,upper⟩ := (top_iff bs t _).mpr ⟨pos,rfl⟩
  constructor
  · rintro ⟨u,v,b,m,h,p⟩
    have := upper b m h
    omega
  · intro h
    exact ⟨by omega,by omega,a,ma,ha,by omega⟩

end Dogma.CreditSafeguard
