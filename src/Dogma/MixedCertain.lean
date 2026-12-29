import Dogma.MixedBasis



set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Basis
def unanimous (r v x) (q : Powers) :=
  !(rule r v x).isEmpty && (rule r v x).all (fun p => p.2==Answer.fixed q)
def Certain (r v x q) :=
  (∃ e,Witness x e) ∧ ∀ e,Witness x e → (e,Answer.fixed q)∈rule r v x

theorem present (r v x e) : (∃ z,(e,z)∈rule r v x) ↔ Witness x e := by
  constructor
  · rintro ⟨z,h⟩
    cases z with
    | openIssue => exact ((unanswered ..).mp h).1
    | fixed q => exact ((fixed ..).mp h).1
  intro w
  by_cases g : Eligible r x (powers v (byRisk x) x.assessment.facts e)
  · exact ⟨_,(fixed ..).mpr ⟨w,rfl,g⟩⟩
  exact ⟨_,(unanswered ..).mpr ⟨w,g⟩⟩

theorem unique (r v x e z q) (h : (e,z)∈rule r v x)
    (j : (e,.fixed q)∈rule r v x) : z=.fixed q := by
  obtain ⟨_,g,k⟩ := (fixed ..).mp j
  cases z with
  | openIssue => exact (((unanswered ..).mp h).2 (g.symm ▸ k)).elim
  | fixed y => exact congrArg Answer.fixed (((fixed ..).mp h).2.1.symm.trans g)

theorem certain (r v x q) : unanimous r v x q=true ↔ Certain r v x q := by
  have nonempty (xs : List (Episodes × Answer)) :
      (!xs.isEmpty)=true ↔ ∃ e z,(e,z)∈xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons y ys =>
      rcases y with ⟨e,z⟩
      exact ⟨fun _ => ⟨e,z,.head _⟩,fun _ => rfl⟩
  simp only [unanimous,Certain,Bool.and_eq_true,nonempty,present,List.all_eq_true,beq_iff_eq]
  apply and_congr_right;intro _
  constructor
  · intro k e m
    obtain ⟨z,l⟩ := (present ..).mpr m
    exact (show z=.fixed q from k (e,z) l) ▸ l
  rintro k ⟨e,z⟩ h
  exact unique _ _ _ _ _ _ h (k e ((present ..).mp ⟨_,h⟩))

def settle (r v x q l c t ys) :=
  if unanimous r v x q && Money.good x t ys && applicable q l x.loss.units c
    then some (Money.amount x c (Money.ledger x t ys)) else none

theorem account (r v x q l c t ys z) : settle r v x q l c t ys=some z ↔
    (∃ e,Witness x e) ∧ ∀ e,Witness x e → (e,q,z)∈pay r v x l c t ys := by
  have choice (b : Bool) (x : Figures) : (if b then some x else none)=some z ↔ b=true ∧ x=z := by
    cases b <;> simp
  simp only [settle,choice,Bool.and_eq_true,certain,Certain,Money.calendar,limited,
    Option.some.injEq,Money.movement,receipt,←received_iff]
  simp only [exists_eq_left']
  constructor
  · rintro ⟨⟨⟨⟨m,j⟩,u⟩,p⟩,w⟩
    exact ⟨m,fun e b => ⟨j e b,u,p,w⟩⟩
  rintro ⟨⟨e,w⟩,h⟩
  obtain ⟨_,a,b,k⟩ := h e w
  exact ⟨⟨⟨⟨⟨e,w⟩,fun f g => (h f g).1⟩,a⟩,b⟩,k⟩

theorem both (v x q l c t ys z) (h : settle .finding v x q l c t ys=some z)
    (m : q.jointAct≠.neither) (u : byRisk x=false) :
    result x=.culpable ∧ x.assessment.facts.blame=.yes ∧
    x.assessment.facts.debtorCaused=true ∧ x.assessment.facts.creditorCaused=true := by
  obtain ⟨⟨e,w⟩,a⟩ := (account ..).mp h
  obtain ⟨k,p,b⟩ := established _ _ _ _ _ _ _ _ _ (a e w) m u
  have no : x.assessment.facts.blame.allows false≠true := by
    intro i
    have y : Witness x {e with breach:=false} := ⟨w.1,i,w.2.2⟩
    have z := (established _ _ _ _ _ _ _ _ _ (a _ y) m u).2.1
    contradiction
  have j := w.2.1
  rw [p] at j
  refine ⟨k,?_,b⟩
  cases g : x.assessment.facts.blame <;> simp [g,Evidence.allows] at no j ⊢
end Dogma.Redress.Shared.Division.Basis
