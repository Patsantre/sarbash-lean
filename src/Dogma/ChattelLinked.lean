import Dogma.ChattelPersonEntry


set_option autoImplicit false
namespace Dogma.Redress.Chattel.PersonOrder.Linked
abbrev Scene := List (Key × Moment)
def time (s : Scene) (x : Claim) :=
  ((s.find? (fun a => a.1==x.debt.key)).map Prod.snd).getD x.low

def valid (xs : List Claim) (s : Scene) :=
  Many.distinct (s.map Prod.fst) &&
    s.all (fun a => decide (a.1 ∈ xs.map (fun x => x.debt.key))) &&
    xs.all (fun x => decide ((x.debt.key,time s x) ∈ s) &&
      (time s x).inside x.low x.high)

theorem honest (xs s) : valid xs s=true ↔
    Many.Distinct (s.map Prod.fst) ∧ (∀ a ∈ s, a.1 ∈ xs.map (fun x => x.debt.key)) ∧
    (∀ x ∈ xs, (x.debt.key,time s x) ∈ s) ∧ Valid xs (time s) := by
  simp only [valid,Valid,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,
    decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨i,a,b⟩
    exact ⟨i,a,fun x h => (b x h).1,fun x h => (b x h).2⟩
  · rintro ⟨i,a,b,c⟩
    exact ⟨i,a,fun x h => ⟨b x h,c x h⟩⟩

def pool (xs : List Claim) (js : List Scene) :=
  xs.filter fun x => js.any fun s => xs.all fun y => (time s x).through (time s y)

theorem member (xs js x) :
    x ∈ pool xs js ↔ ∃ s ∈ js, First xs (time s) x := by
  simp only [pool,List.mem_filter,List.any_eq_true,List.all_eq_true,First]
  constructor
  · rintro ⟨a,s,m,e⟩
    exact ⟨s,m,a,e⟩
  · rintro ⟨s,m,a,e⟩
    exact ⟨a,s,m,e⟩

theorem subset (xs js x) (ok : ∀ s ∈ js, valid xs s=true)
    (m : x ∈ pool xs js) : x ∈ candidates xs := by
  obtain ⟨s,n,r,y⟩ := (member ..).mp m
  have v := ((honest ..).mp (ok s n)).2.2.2
  apply (Chattel.member ..).mpr
  refine ⟨r,fun a b => ?_⟩
  exact Moment.inclusive ((Bool.and_eq_true ..).mp (v x r)).1
    (Moment.inclusive (y a b) ((Bool.and_eq_true ..).mp (v a b)).2)
end Dogma.Redress.Chattel.PersonOrder.Linked
