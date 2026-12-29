import Dogma.ChoiceTogetherDecision
import Dogma.MixedBan




set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Alternative.Entire
open Abstain Abstain.Together MixedBan
variable (h : History) (t : Moment) (r : Parts.Rules) (xs : List Event) (v : Interpretation)

def selection : Option Subject :=
  match route h t r xs v with
  | .prior => choose h t r v.timing xs
  | .kept i => some ⟨h.stop,r.a.d,i⟩
  | .gap => none

def resolution : Option Clock.Decision :=
  match route h t r xs v with
  | .prior => decideWithForms r t xs (some (h,v.timing))
  | _ => decision h t r xs v

def witnesses : List (Pick × Status) :=
  match route h t r xs v with
  | .prior => forms h t r v.timing xs
  | .kept i => [(.silent h.stop i,status h t r xs (.silent h.stop i))]
  | .gap => []

theorem selected_iff (f) : selection h t r xs v=some f ↔
    (Fallback h t r xs v ∧ Together.Clear h t r v.timing xs f) ∨
    ∃ i,Facts h t r xs v i ∧ f=⟨h.stop,r.a.d,i⟩ := by
  simp only [selection,←prior_iff,←route_iff,←choose_iff]
  cases route h t r xs v <;> simp [eq_comm]

theorem resolution_iff (q) : resolution h t r xs v=some (.decided q) ↔
    (Fallback h t r xs v ∧ answer h t r v.timing xs=some q) ∨
    ((∃ i,Facts h t r xs v i) ∧ q=.discharged) := by
  unfold resolution
  cases e : route h t r xs v <;> simp [MixedBan.decision_iff,←prior_iff,←route_iff,e,decide_iff]

theorem witnesses_iff (p s) : (p,s)∈witnesses h t r xs v ↔
    (Fallback h t r xs v ∧ Leading h t r v.timing xs p ∧ StatusOf h t r xs p s) ∨
    ∃ i,Facts h t r xs v i ∧ p=.silent h.stop i ∧ s=.restraint .completed := by
  have e (i) (a : route h t r xs v=.kept i) :=
    (completed h t r xs v ((route_iff ..).mp a)).2
  simp only [witnesses,←prior_iff,←route_iff]
  cases k : route h t r xs v with
  | gap => simp
  | prior => simp [forms_iff]
  | kept i => simp [e i k]

theorem legal {f} (k : selection h t r xs v=some f) :
    f.which∈r.a.acts ∧ f.when.through t=true ∧
    f.who=beforeChoice r.view.reading r.a f.when ∧
    (∃ p s,(p,s)∈witnesses h t r xs v) ∧
    ∀ p s,(p,s)∈witnesses h t r xs v → subject r p=f ∧ StatusOf h t r xs p s := by
  rcases (selected_iff ..).mp k with ⟨a,m⟩|⟨i,c,rfl⟩
  · have w := beforeAny _ _ _ _ _ ((choose_iff ..).mpr m)
    obtain ⟨p,n⟩ := m.witness
    rw [witnesses,(prior_iff ..).mpr a]
    exact ⟨w.1,w.2.1,w.2.2.1,⟨p,_,(forms_iff ..).mpr ⟨n,(status_iff ..).mp rfl⟩⟩,
      fun _ _ j => ⟨m.all _ ((forms_iff ..).mp j).1,((forms_iff ..).mp j).2⟩⟩
  have endD := allDebtor _ _ _ _ _ c.1 h.stop
    (by simp [Moment.through,c.1.valid.2.2.1]) (by simp [Moment.through])
  rw [witnesses,(route_iff ..).mpr c]
  refine ⟨c.2.2.1,c.1.reached,endD.symm,⟨_,_,.head _⟩,?_⟩
  intro p s l
  simp at l
  obtain ⟨rfl,rfl⟩ := l
  exact ⟨rfl,(status_iff ..).mp rfl⟩

theorem allForms {f} (k : selection h t r xs v=some f) (q) :
    resolution h t r xs v=some (.decided q) ↔
    ∀ p s,(p,s)∈witnesses h t r xs v → response r.a p s=some q := by
  cases e : route h t r xs v with
  | gap => simp [selection,e] at k
  | kept i =>
    have c := (completed h t r xs v ((route_iff ..).mp e)).2
    simp [resolution,e,decision,c,witnesses,response,eq_comm]
  | prior =>
    have b : choose h t r v.timing xs=some f := by simpa [selection,e] using k
    simp only [resolution,witnesses,e,decide_iff,consequence _ _ _ _ _ b q,forms_iff,
      ←status_iff,exists_eq_left']
    constructor
    · rintro y p s ⟨a,rfl⟩; exact y p a
    exact fun y p a => y p _ ⟨a,rfl⟩

theorem retained (z) (k : decision h t r xs v=some z) :
    resolution h t r xs v=some z := by
  unfold resolution
  cases e : route h t r xs v with
  | gap | kept => exact k
  | prior =>
    have p := (preserve h t r xs v ((prior_iff ..).mp e)).2.2
    exact preserves _ _ _ _ _ (p.symm.trans k)



theorem hasAction (pos : Positive r) :
    resolution h t r xs v=decision h t r xs v := by
  cases e : route h t r xs v with
  | gap | kept => simp [resolution,e]
  | prior =>
    have same : answer h t r v.timing xs=ask h t r v.timing xs := by
      cases k : choose h t r v.timing xs with
      | none => simp [answer,k]
      | some f =>
        have c := (choose_iff ..).mp k
        obtain ⟨p,m⟩ := c.witness
        cases p with
        | silent u i => exact (notBans r pos m.1.1).elim
        | regular x =>
          have w : Parts.Wins r (Parts.line r t xs) x :=
            ⟨m.1.1,m.1.2,fun y b v => m.2 (.regular y) ⟨b,v⟩⟩
          exact (former _ _ _ _ _ ((mixed h t r v.timing xs pos x).mpr ⟨c.base,w⟩)).2
    simp only [resolution,decision,e,decideWithForms,decideAt,same]
    cases Parts.decideAt r t xs <;> rfl

theorem bansOnly (only : Bans r.a) :
    selection h t r xs v=choose h t r v.timing xs ∧
    resolution h t r xs v=decideWithForms r t xs (some (h,v.timing)) := by
  have a : Fallback h t r xs v := .inl fun c => notBans r c.kinds.1 only
  simp [selection,resolution,(prior_iff ..).mpr a]

theorem noNewClaim {i} (k : Facts h t r xs v i) (u) (le : t.through u=true)
    (later : Base h u r xs) :
    selection h u r xs v=some ⟨h.stop,r.a.d,i⟩ ∧
    resolution h u r xs v=some (.decided .discharged) ∧
    ∀ ds,demands h u r xs v ds=false := by
  have q := noSecond h t r xs v k.1.kinds.1 i u
    (by simp [stage,(route_iff ..).mpr k]) le later
  obtain ⟨a,_⟩ := (outcome_iff ..).mp q.1
  have n := ((MixedBan.fixed_iff _ _ _ _ _ k.1.kinds.1 _ _).mp a).2
  exact ⟨(selected_iff ..).mpr (.inr ⟨i,n,rfl⟩),retained _ _ _ _ _ _ q.2.2.1,q.2.2.2⟩

end Dogma.Alternative.Entire
