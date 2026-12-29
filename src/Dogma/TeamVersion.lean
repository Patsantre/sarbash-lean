import Dogma.TeamDefault



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Edition

def key (v : Form) := (v.header.debt.deal,v.header.debt.key,v.header.clause)

def choice (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  united v s u &&
  match force with
  | some f => f==v
  | none => s.all fun x =>
    let f := x.what.2
    !(key f==key v && united f s u) || f==v

def Current (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  united v s u=true ∧
  match force with
  | some f => f=v
  | none => ∀ f, key f=key v → united f s u=true → f=v

theorem criterion (v s u force) : choice v s u force=true ↔ Current v s u force := by
  cases force with
  | some f => simp [choice,Current]
  | none =>
    simp only [choice,Current,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
    apply and_congr_right;intro _
    constructor
    · intro h f e a
      obtain ⟨x,k,_,_,b⟩ := ((united_iff ..).mp a).2.2.2.2 f.header.debt.creditor (by simp)
      simpa [b,e,a] using h x k
    · intro g x _
      by_cases e : key x.what.2=key v ∧ united x.what.2 s u=true
      · exact .inr (g _ e.1 e.2)
      · left
        by_cases f : key x.what.2=key v
        · have n := Bool.eq_false_iff.mpr (fun z => e ⟨f,z⟩)
          simp [n]
        · simp [f]

theorem unique {v w s u force} (h : choice v s u force=true) (j : choice w s u force=true)
    (k : key v=key w) : v=w := by
  rw [criterion] at h j
  cases force with
  | none => exact j.2 v k h.1
  | some f => exact h.2.symm.trans j.2

def quote (v s u force ask paid) :=
  if choice v s u force then available v s u ask paid else none

theorem quote_iff (v s u force ask paid n) :
    quote v s u force ask paid = some n ↔ Current v s u force ∧
    ∃ r, CanAsk v s u r ask paid ∧ n=capacity r v.header.debt.debtor ask paid v.parts := by
  rw [←available_iff,←criterion]
  unfold quote
  split <;> simp_all

end Dogma.Personal.Team.Book.Edition
