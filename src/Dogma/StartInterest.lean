import Dogma.OverlapTests


set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Overdue.Overlap
theorem prior (b : Bond) (s : Moment) (es : List (Item Delivery)) :
    volume b ⟨s.day,0⟩ (es.filter fun x => decide (x.time.day<s.day)) ≤ volume b s es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    by_cases k : e.time.day<s.day
    · have p : e.time.through s=true := (Moment.through_iff ..).mpr (Or.inl k)
      have q : e.time.through ⟨s.day,0⟩=true := (Moment.through_iff ..).mpr (Or.inl k)
      simp only [List.filter,decide_eq_true k,if_true,volume,p,q]
      exact Nat.add_le_add_left ih _
    · simp [List.filter,k,volume]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
theorem firstCapital (b : Book) (m : Moment) (burden : Nat → Evidence)
    (h : capital .quotation b burden m.day=some (openAmount b m.day)) :
    outstanding b m burden m.day=some (atStart b m) := by
  have k : atStart b m ≤ openAmount b m.day := by
    unfold atStart openAmount delivered firstDay
    have p := prior b.reason.debt m b.payments
    omega
  simp [outstanding,h,Nat.min_eq_right k]
theorem laterCapital (b m f d) (h : d≠m.day) :
    outstanding b m f d=capital .quotation b f d := by
  simp [outstanding,h]
theorem market (b s r d n) (h : r.special=none) (k : ratesAt b s r d=some n) :
    ∃ q ∈ r.table, b.reason.debt.creditor=r.forum.creditor ∧
      b.reason.debt.object=.money q.currency ∧ q.market=r.forum.home.address ∧
      q.issuer=true ∧ q.product=.retailDeposit ∧
      q.lo≤d ∧ d≤q.hi ∧ q.known≤s.day ∧ d≤s.day ∧ q.rate=n := by
  unfold ratesAt at k
  rw [h] at k
  exact (required _ _ _ _ _ _).mp ((confirmed _ _ .book _ _ _ _).mp k).1

theorem assessed (b t k c s es r p l use burden rates days year z)
    (h : fromBook b t k c s es r p l use burden rates days year = some z)
    (different : r≠.penalty) :
    ∃ i, price (outstanding b t.stamp burden) (ratesAt b s rates) t.stamp.day
        (c.day+1-t.stamp.day) days year=some i ∧
      combined b t k c s es r i p l use=some z := by
  obtain ⟨_,_,_,_,_,_,i,u,v⟩ := (fromBook_iff ..).mp h
  exact ⟨i,by simpa [interestFor,different] using u,v⟩

namespace Trials
def collect (n pos : Nat) (r := gazette) :=
  fromBook (Overdue.Trials.file n) {t with stamp:=⟨3,pos⟩} keys cut cut [] .interest
    0 0 .common Overdue.Trials.responsible r 365 (fun _ => 365)
def alternate : Special := ⟨.agreement,Overdue.Trials.debt,3,4,3,.yes,73000⟩
def expense (x : Publication) := {gazette with table:=[x]}
def offerRate := Overdue.Trials.rate 7 2 10 2 36500
theorem beforeOrAfter :
    collect 10000 11=some ⟨100,0,0⟩ ∧ collect 10000 12=none ∧ collect 10000 13=none ∧
    collect 5000 11=some ⟨150,0,0⟩ ∧ collect 5000 12=some ⟨100,0,0⟩ ∧
    collect 5000 13=some ⟨100,0,0⟩ := by repeat' first | apply And.intro | rfl
theorem differentPublication :
    collect 5000 13 {gazette with forum:=⟨8,.individual 7⟩}=none ∧
    collect 5000 13 (expense {offerRate with market:=8})=none ∧
    collect 5000 13 (expense {offerRate with currency:=7})=none ∧
    collect 5000 13 (expense {offerRate with known:=5})=none ∧
    collect 5000 13 (expense {offerRate with product:=.key})=none ∧
    collect 5000 13 {gazette with table:=[],special:=some alternate}=some ⟨200,0,0⟩ ∧
    collect 5000 13 {gazette with special:=some {alternate with known:=5}}=none ∧
    collect 5000 13 {gazette with special:=some {alternate with
      debt:={alternate.debt with key:=777}}}=some ⟨100,0,0⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Overdue.Overlap
