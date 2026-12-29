import Dogma.PromiseDelivered
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Promise.Natural

def damage (f : File) (k q : Nat) : DebtBalance := ⟨f,f.debt,k,q,.damages⟩

def room (c : Cover) := ∀ n, c.guaranty.totalPaymentLimit=some n → c.spent<n

theorem value_pos (c f t k q) :
    0<amount (prepare c (damage f k q) t) q ↔ 0<q ∧ room c := by
  dsimp only [amount,prepare,room]
  cases c.guaranty.totalPaymentLimit <;> simp <;> omega

theorem sameCoverage (c f k q t) :
    Within c (damage f k q) t ↔ Within c (damage f k 1) t := by
  simp [Within,damage,Basis]

theorem possible_iff (c f t k q) :
    (∃ r, recover c (damage f k q) t=some r) ↔
      Within c (damage f k 1) t ∧ 0<q ∧ room c := by
  simp only [recover_iff,damage]
  change (∃ r, Within c (damage f k q) t ∧
      0<amount (prepare c (damage f k q) t) q ∧ r=_) ↔ _
  rw [sameCoverage c f k q t,value_pos]
  constructor
  · rintro ⟨_,a,b,_⟩;exact ⟨a,b⟩
  rintro ⟨a,b⟩;exact ⟨_,a,b,rfl⟩

theorem sensitivity (c f t k) :
    unpriced c f t k=.unknown ↔
      (recover c (damage f k 0) t=none ∧
       ∀ q, 0<q → ∃ r, recover c (damage f k q) t=some r) := by
  have zero : recover c (damage f k 0) t=none := by
    cases h : recover c (damage f k 0) t with
    | none => rfl
    | some y => exact False.elim (Nat.lt_irrefl 0
        (((possible_iff ..).mp ⟨y,h⟩).2.1))
  have test : unpriced c f t k=.unknown ↔
      (recover c (damage f k 1) t).isSome=true := by
    unfold unpriced
    unfold damage
    split <;> simp [*]
  rw [test,Option.isSome_iff_exists,possible_iff]
  constructor
  · rintro ⟨cov,_,cap⟩
    exact ⟨zero,fun q pos => (possible_iff ..).mpr ⟨cov,pos,cap⟩⟩
  rintro ⟨_,h⟩
  exact (possible_iff ..).mp (h 1 (by decide))

theorem impossible_iff (c f t k) : unpriced c f t k=.known none ↔
    ∀ q, recover c (damage f k q) t=none := by
  constructor
  · intro no q
    cases h : recover c (damage f k q) t with
    | none => rfl
    | some y =>
      obtain ⟨cov,_,cap⟩ := (possible_iff ..).mp ⟨y,h⟩
      obtain ⟨u,h1⟩ := (possible_iff c f t k 1).mpr ⟨cov,by decide,cap⟩
      unfold damage at h1
      simp [unpriced,h1] at no
  intro all
  have one := all 1
  unfold damage at one
  simp [unpriced,one]

def Nonmoney (f : File) := ∀ d, f.debt.object≠.money d

theorem usual_iff (c f t xs a k loss z r)
    (ok : read c f t xs a k loss=some z) (other : Nonmoney f) :
    z.usual=.known (some r) ↔
      ∃ q, loss=some q ∧ Within c (damage f k 1) t ∧ 0<q ∧ room c ∧
      r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,f.debt.key,.money k,
        amount (prepare c (damage f k q) t) q⟩ := by
  have eq : z.usual=(match (generalizing := false) loss with
    | none => unpriced c f t k
    | some q => .known (recover c (damage f k q) t)) := by
    rw [((read_iff ..).mp ok).2.2.1]
    cases d : f.debt.object <;> cases loss <;> simp [ordinary,d,damage] <;> exact False.elim (other _ d)
  rw [eq]
  cases loss with
  | none =>
    simp only [unpriced]
    split <;> simp
  | some q =>
    simp only [Amount.known.injEq,Option.some.injEq,exists_eq_left',recover_iff]
    rw [sameCoverage c f k q t]
    dsimp only [damage]
    change (_ ∧ 0<amount (prepare c (damage f k q) t) q ∧ _) ↔ _
    rw [value_pos,and_assoc]

end Dogma.Personal.Promise.Natural
