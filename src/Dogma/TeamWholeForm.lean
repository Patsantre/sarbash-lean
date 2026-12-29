import Dogma.TeamAllocationSum





set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Whole
open Edition (key)

def layout (v : Form) :=
  proper v || (v.parts==[] && read v==some Rule.all)

def complete (v : Form) (s : List Sign) (t : Moment) :=
  layout v && Act.common v.header (s.map project) t &&
  (v.header.debt.creditor::v.header.members).all (accepts v s t)

theorem complete_iff (v s t) :
    complete v s t=true ↔
    (proper v=true ∨ v.parts=[] ∧ read v=some Rule.all) ∧
    Act.Given v.header (s.map project) t ∧
    ∀ i ∈ v.header.debt.creditor::v.header.members,
      ∃ x ∈ s, x.time.through t=true ∧ x.deal=v.header.debt.deal ∧ x.what=(i,v) := by
  simp [complete,layout,Act.common_iff,accepts,List.all_eq_true,List.any_eq_true,and_assoc]

theorem includes (v s t) (h : united v s t=true) : complete v s t=true := by
  simp only [united,Bool.and_eq_true] at h
  simp [complete,layout,h.1.1,h.1.2,h.2]

def choice (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  complete v s u &&
  match force with
  | some f => f==v
  | none => s.all fun x =>
    let f := x.what.2
    !(key f==key v && complete f s u) || f==v

def Current (v : Form) (s : List Sign) (u : Moment) (force : Option Form) :=
  complete v s u=true ∧
  match force with
  | some f => f=v
  | none => ∀ f, key f=key v → complete f s u=true → f=v

theorem criterion (v s u force) : choice v s u force=true ↔ Current v s u force := by
  cases force with
  | some f => simp [choice,Current]
  | none =>
    simp only [choice,Current,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
    apply and_congr_right;intro _
    constructor
    · intro h f e a
      obtain ⟨x,k,_,_,b⟩ := ((complete_iff ..).mp a).2.2 f.header.debt.creditor (by simp)
      simpa [b,e,a] using h x k
    · intro g x _
      by_cases e : key x.what.2=key v ∧ complete x.what.2 s u=true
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

end Dogma.Personal.Team.Book.Account.Whole
