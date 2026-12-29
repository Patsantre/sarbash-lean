import Dogma.OffsetClockSync
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

theorem receiptDay (t : Terms) (d : Nat) :
    t.receipt.through (evening t d)=true ↔ t.receipt.day≤d :=
  evening_iff _ _ _ (Nat.le_max_left ..)
theorem cashDay (t d) :
    (fromLife (payment t)).through (evening t d)=true ↔ t.cashDay≤d :=
  evening_iff _ _ _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
theorem bookedDay (t d) :
    (fromLife (booking t)).through (evening t d)=true ↔ t.postDay≤d :=
  evening_iff _ _ _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem orders (t) : MoneyFirst t ∨ ArrivedFirst t ∨ t.receipt=fromLife (payment t) := by
  simp only [MoneyFirst,ArrivedFirst,Moment.before_iff]
  by_cases a : t.receipt.day=(fromLife (payment t)).day
  · by_cases b : t.receipt.pos=(fromLife (payment t)).pos
    · exact Or.inr (Or.inr (slots _ _ a b))
    omega
  omega

theorem netSeen (t) (h : Regular t) (ok : Proper t) (d v)
    (a : on t d=some v) :
    0<v.2.2.1 ↔ t.receipt.through d=true := by
  have pos := ok.2
  have ample := (bigger _ ok).1
  rcases orders t with l|r|tie
  · rw [later _ h ok l] at a
    cases Option.some.inj a
    split
    · simp [both,pos, *]
    · split <;> simp [afterPay,beginAt, *]
  · rw [earlier _ h ok r] at a
    cases Option.some.inj a
    split
    · rename_i cash
      have order := (Moment.before_iff ..).mp r
      have done := (Moment.through_iff ..).mp cash
      have delivered : t.receipt.through d=true := by rw [Moment.through_iff];omega
      split <;> simp [both,over,delivered,pos,ample]
    · split <;> simp [beginAt,beforeMoney,ample, *]
  by_cases got : t.receipt.through d=true
  · rw [tied _ tie _ got] at a;contradiction
  have empty : through (tape t) d=[] := by
    have b : (fromLife (payment t)).through d≠true := tie ▸ got
    unfold tape
    split <;> simp [through,List.filter_cons,delivery,transfer,got,b]
  have blank : on t d=some (beginAt t) := by
    unfold on now explainAll;rw [empty];rfl
  cases Option.some.inj (blank.symm.trans a)
  simp [beginAt,got]

def DailySync (t : Terms) :=
  t.receipt.day=t.postDay ∧ (MoneyFirst t ∨ (ArrivedFirst t ∧ size t 0=t.posted))

theorem evenings (t) (h : Regular t) (ok : Written t t.postDay) :
    (∀ d, 1≤d → d≤t.postDay → on t (evening t d)=some (postedAt t (evening t d))) ↔ DailySync t := by
  obtain ⟨good,seen,_⟩ := whole _ h ok
  have day := days t h
  have low := (Moment.through_iff ..).mp h.first
  have due := (Moment.through_iff ..).mp h.sent
  have high := (Moment.through_iff ..).mp seen
  simp only [fromLife,start,booking] at low high
  constructor
  · intro all
    have first := all t.receipt.day (by omega) (by omega)
    have pos := (netSeen t h good _ _ first).mpr
      ((receiptDay ..).mpr (Nat.le_refl _))
    have due : t.postDay≤t.receipt.day := by
      simp only [postedAt,bookedDay,cashDay] at pos
      split at pos
      · assumption
      split at pos <;> simp [beginAt,afterPay] at pos
    have through := (Moment.through_iff ..).mp seen
    change t.receipt.day<t.postDay ∨ t.receipt.day=t.postDay ∧ _ at through
    refine ⟨by omega,?_⟩
    rcases orders t with q|q|q
    · exact Or.inl q
    · refine Or.inr ⟨q,?_⟩
      have eq := all t.postDay (by omega) (Nat.le_refl _)
      rw [earlier _ h good q,if_pos ((cashDay ..).mpr day.2)] at eq
      unfold postedAt at eq
      rw [if_pos ((bookedDay ..).mpr (Nat.le_refl _))] at eq
      split at eq
      · assumption
      have no := congrArg (fun y : Observation => y.2.2.2.2) (Option.some.inj eq)
      contradiction
    · have eq := first
      rw [tied _ q _ ((receiptDay ..).mpr (Nat.le_refl _))] at eq
      contradiction
  rintro ⟨date,q|⟨q,amount⟩⟩ d _ _
  · rw [later _ h good q]
    simp only [postedAt,receiptDay,bookedDay,date]
  · rw [earlier _ h good q]
    have before := (Moment.before_iff ..).mp q
    change t.receipt.day<t.cashDay ∨ t.receipt.day=t.cashDay ∧ _ at before
    have same : t.cashDay=t.postDay := by omega
    simp only [postedAt,receiptDay,bookedDay,cashDay,date,same,if_pos amount]
    split <;> simp_all

def Complete (t : Terms) :=
  ∀ d, 1≤d → d≤t.postDay → Written t d

def Shared (t : Terms) :=
  ∀ d, 1≤d → d≤t.postDay → ∃ v, oldDay t d=some v ∧ on t (evening t d)=some (readAs v)

theorem allDays (t) (h : Regular t) : Shared t ↔ Complete t ∧ DailySync t := by
  have le := days t h
  constructor
  · intro all
    have valid : Complete t := by
      intro d a b
      obtain ⟨_,seen,_⟩ := all d a b
      exact ((Ledger.prior_iff ..).mp seen).1
    refine ⟨valid,?_⟩
    have endOK := valid t.postDay (by omega) (Nat.le_refl _)
    have good := (whole _ h endOK).1
    have dayOK (d) (a : 1≤d) (b : d≤t.postDay) :
        on t (evening t d)=some (postedAt t (evening t d)) := by
      obtain ⟨v,r,now⟩ := all d a b
      rw [manual,←((projection t h good d v).mp r).2,now]
    exact (evenings _ h endOK).mp dayOK
  rintro ⟨valid,exact'⟩ d a b
  have ok := valid _ (by omega) (Nat.le_refl _)
  have good := (whole _ h ok).1
  exact ⟨_,(projection t h good d _).mpr ⟨valid _ a b,rfl⟩,
    by rw [(evenings _ h ok).mpr exact' d a b,manual]⟩
end Dogma.Offset.Clock
