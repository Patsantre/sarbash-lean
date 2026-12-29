import Dogma.HarmNoAnnex



set_option autoImplicit false
namespace Dogma.Guarantee.Harm.Before.Presentation

def aggregate (p : Packet) : List Expense → Option Split
  | [] => some zero
  | e::es => do
    let a ← award p e
    let b ← aggregate p es
    return add a b

inductive Aggregate (p : Packet) : List Expense → Split → Prop
  | nil : Aggregate p [] zero
  | cons {e es a b} : Entitled p e a → Aggregate p es b → Aggregate p (e::es) (add a b)

theorem aggregate_iff (p es z) : aggregate p es=some z ↔ Aggregate p es z := by
  constructor
  · induction es generalizing z with
    | nil =>
      intro h
      exact Option.some.inj h ▸ Aggregate.nil
    | cons e es ih =>
      intro h
      obtain ⟨a,v,g⟩ := Option.bind_eq_some.mp h
      obtain ⟨b,u,d⟩ := Option.bind_eq_some.mp g
      have eq : add a b=z := Option.some.inj d
      rw [← eq]
      exact .cons ((award_iff ..).mp v) (ih b u)
  · intro h
    induction h with
    | nil => rfl
    | cons v _ ih => simp [aggregate,(award_iff ..).mpr v,ih]

theorem aggregate_once (p es z) (r : Aggregate p es z) :
    z.bank+z.applicant+prior es=damage p es ∧ damage p es≤actual es ∧ z.borrowing=0 := by
  induction r with
  | nil => exact ⟨rfl,Nat.le_refl _,rfl⟩
  | @cons e es a b h _ ih =>
    have n := (once _ _ _ ((award_iff ..).mpr h)).1
    rw [establish,if_pos ((recorded_iff ..).mpr h.1)] at n
    have eq := Option.some.inj n
    have br := h.2.2.1
    have bound := real_bound p e
    simp only [damage,actual,prior,List.map,Dogma.Injury.Value.total,add] at ih ⊢
    unfold ceiling at eq bound
    omega

def run (h : History) (b : Nat) (es : List Expense) : Option Split := do
  if separate h es then
    let z ← payment h b
    let u ← aggregate (dossier h) es
    return add z u
  else none

def Outcome (h : History) (b : Nat) (es : List Expense) (z : Split) :=
  Many.Distinct (losses h es) ∧ EventKeys.Unique (operations h ++ events es) ∧
  ∃ a c, PaymentFacts h b a ∧ Aggregate (dossier h) es c ∧ z=add a c

theorem run_iff (h b es z) : run h b es=some z ↔ Outcome h b es z := by
  unfold Outcome
  simp only [← Many.distinct_iff,← EventKeys.distinct_iff,← payment_iff,← aggregate_iff]
  cases i : payment h b <;> cases j : aggregate (dossier h) es <;>
    simp [run,separate,i,j,and_assoc,eq_comm (a:=z)]

theorem lines (p es z) (r : Aggregate p es z) (e) (m : e ∈ es) :
    ∃ a, Entitled p e a := by
  induction r with
  | nil => cases m
  | cons h _ ih =>
    rcases List.mem_cons.mp m with k|k
    · subst e
      exact ⟨_,h⟩
    · exact ih k

theorem balance (h b es z) (r : run h b es=some z) :
    z.bank+z.applicant+prior es=principalLoss h+damage (dossier h) es ∧
    damage (dossier h) es≤actual es ∧ z.borrowing=0 := by
  obtain ⟨_,_,a,c,v,g,rfl⟩ := (run_iff ..).mp r
  have w := payment_once h b a v
  have d := aggregate_once _ _ _ g
  simp only [add]
  omega

theorem preserves {h b es z} (r : Before.run h b es=some z) : run h b es=some z := by
  obtain ⟨u,v,a,c,p,g,k⟩ := (Before.run_iff ..).mp r
  refine (run_iff ..).mpr ⟨u,v,a,c,p,?_,k⟩
  clear u v k r
  induction g with
  | nil => exact .nil
  | cons y _ ih =>
    exact .cons ((award_iff ..).mp (keep ((Before.award_iff ..).mpr y))) ih

theorem noPayout (p m es z) :
    run (.denied p m) 0 es=some z ↔
    Many.Distinct (es.map Expense.loss) ∧ EventKeys.Unique (p.f.main.demand::events es) ∧
      refused p m=true ∧ Aggregate p es z := by
  have k (x : Split) : add zero x=x := by cases x; simp [zero,add]
  simp only [run_iff,Outcome,losses,operations,dossier,←payment_iff,payment,
    beq_self_eq_true,Bool.and_true,List.cons_append,List.nil_append]
  cases refused p m <;> simp [k]
  intro _ _
  exact ⟨fun ⟨x,h,r⟩ => r.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩
end Dogma.Guarantee.Harm.Before.Presentation
