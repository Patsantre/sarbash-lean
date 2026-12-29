import Dogma.OfferGrounds



set_option autoImplicit false
namespace Dogma.OfferScale.MeasuredLot.Credit
open Redress.Cooperate

def view (x : Input) (p : Instalments.Policy) :=
  {x with paid:=x.paid.filter (Instalments.admissible (p.forDebt x.debt))}

def received (x : Input) (p : Instalments.Policy) :=
  balance x.debt x.offer.act.time (view x p).paid

theorem member (x p e) : e ∈ (view x p).paid ↔
    e ∈ x.paid ∧ ((Qualifies x.debt e ∧ e.what.units = x.debt.units) ∨
      Instalments.Divisible (p.forDebt x.debt) e) := by
  simp [view,List.mem_filter,Instalments.admissible_iff,Instalments.Policy.forDebt]

theorem one (x : Input) (p : Instalments.Policy) (e : Item Delivery) (place) :
    received {x with paid:=[e]} p =
      Instalments.actual (p.forDebt x.debt) ⟨e,place,true⟩ x.offer.act.time := by
  simp [received,view,Instalments.actual,List.filter]
  cases Instalments.admissible (p.forDebt x.debt) e <;> rfl

theorem due (x p) : (rest (view x p)).units = (received x p).openAmount := rfl

def clean (x : Input) :=
  x.reply.time.through x.cut && Trace.ordered (Diary.events x) &&
  x.paid.all (fun e => x.debt.direct e) && decide (volume x.debt x.offer.act.time x.paid ≤ x.debt.units)

def Facts (x : Input) := Diary.AtCut x ∧ (∀ e ∈ x.paid, Qualifies x.debt e) ∧
  ∃ n, Received x.debt x.offer.act.time x.paid n ∧ n ≤ x.debt.units

theorem clean_iff (x) : clean x = true ↔ Facts x := by
  simp [clean,Facts,Diary.AtCut,Trace.ordered_iff,List.all_eq_true,Dogma.direct_iff,← received_iff,and_assoc]

def refusal (x : Input) (p : Instalments.Policy) :=
  if clean x then checked (view x p) p else none

def decideCase (x : Input) (p : Instalments.Policy) (a : Help) :=
  if clean x then either (view x p) p a else none

theorem refusal_iff (x p z n) : refusal x p = some (z,n) ↔
    Facts x ∧ Diary.AtCut (view x p) ∧ inspect (view x p) p = z ∧
      (received x p).openAmount = n := by
  unfold refusal
  split
  next h => simp only [(clean_iff ..).mp h,true_and,← due,MeasuredLot.result,← OfferScale.balance_iff]; rfl
  next h => simp [← clean_iff,h]

theorem delay_iff (x p) : (∃ n, refusal x p = some (.yes,n)) ↔
    Facts x ∧ Claim (view x p) p := by
  simp only [refusal,←clean_iff,←yes]
  split <;> simp_all

theorem decision (x p a) : decideCase x p a = some .yes ↔
    Facts x ∧ (Claim (view x p) p ∨
      ∃ b ∈ a.events, Basis (assistance (view x p) a) b) := by
  simp only [decideCase,←clean_iff,←either_iff]
  split <;> simp_all

theorem terms (x : Input) (p : Instalments.Policy)
    (h : p.together = true ∨ p.separable = false) (e) (i : e ∈ (view x p).paid) :
    e.what.units = x.debt.units := by
  rcases ((member ..).mp i).2 with q | q
  · exact q.2
  · simp only [Instalments.Divisible,Instalments.Policy.forDebt] at q
    rcases h with h|h <;> simp [h] at q

theorem noCredit (x : Input) (p : Instalments.Policy)
    (h : p.together = true ∨ p.separable = false)
    (s : ∀ e ∈ x.paid, e.what.units < x.debt.units) :
    (view x p).paid = [] := by
  cases j : (view x p).paid with
  | nil => rfl
  | cons e es =>
    have i : e ∈ (view x p).paid := by rw [j]; exact List.mem_cons_self ..
    exact (Nat.ne_of_lt (s e ((member ..).mp i).1) (terms x p h e i)).elim

theorem noBypass (x : Input) (p : Instalments.Policy)
    (h : p.together = true ∨ p.separable = false)
    (s : ∀ e ∈ x.paid, e.what.units < x.debt.units)
    (u : x.offer.act.what.units < x.debt.units) :
    ¬ Claim (view x p) p := by
  have j := noCredit x p h s
  have n : (rest (view x p)).units = x.debt.units := by
    change x.debt.units - volume x.debt x.offer.act.time (view x p).paid = _
    rw [j,volume,Nat.sub_zero]
  intro w
  rcases w.2.1 with q | q
  · exact Nat.ne_of_lt u (q.trans n)
  · have a := q.2.2
    rcases a with t | ⟨t,_⟩
    · exact Nat.ne_of_lt u (t.2.trans n)
    · simp only [Instalments.Divisible,Instalments.Policy.forDebt,tender] at t
      rcases h with h|h <;> simp [h] at t

theorem preserved (x : Input) (p : Instalments.Policy) (a : Help) (r : Facts x)
    (s : ∀ e ∈ x.paid, Instalments.admissible (p.forDebt x.debt) e = true) :
    refusal x p = checked x p ∧ decideCase x p a = either x p a := by
  have same (es : List (Item Delivery)) (j : ∀ e ∈ es,
       Instalments.admissible (p.forDebt x.debt) e = true) :
      es.filter (Instalments.admissible (p.forDebt x.debt)) = es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have pass := j e (List.mem_cons_self ..)
      have tail := ih (fun y i => j y (List.mem_cons_of_mem _ i))
      simp [List.filter,pass,tail]
  have y : view x p = x := by simp [view,same _ s]
  simp [decideCase,refusal,(clean_iff ..).mpr r,y]

end Dogma.OfferScale.MeasuredLot.Credit
