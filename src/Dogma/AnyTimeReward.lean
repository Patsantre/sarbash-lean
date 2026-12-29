import Dogma.AnyTime
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Priority.AnyTime.Reward
open DemandTime




structure Case where
  facts : Rescue.File
  rules : Search
  calls : List (Item Call)

def seen (r : Case) (b : Bond) :=
  r.calls.filter fun x => x.time.through r.facts.cutoff && directed b x

theorem seen_iff (r b x) :
    x∈seen r b ↔ x∈r.calls ∧ x.time.through r.facts.cutoff=true ∧ Directed b x := by
  simp [seen,List.mem_filter,directed_iff]

def check (r : Case) : Option (Bond × Answer) :=
  (Rescue.reward r.facts).map fun b => (b,consult b r.facts.cutoff r.rules)

theorem check_iff (r b) : check r=some (b,.general ⟨314,0⟩) ↔
    Rescue.Earned r.facts b ∧ Gap b r.facts.cutoff r.rules := by
  simp only [check,←Rescue.reward_iff,←consult_iff]
  cases Rescue.reward r.facts <;> simp
  rintro rfl; rfl



def ready (r : Case) (b : Bond) :=
  Trace.ordered (seen r b) && (seen r b).all fun x =>
    x.uid != b.source && r.facts.discovered.any (fun f => f.found.earlier x.time)

def Later (r : Case) (b : Bond) :=
  Trace.Admissible (seen r b) ∧ ∀ x∈seen r b, x.uid≠b.source ∧
    ∃ f, r.facts.discovered=some f ∧ f.found.earlier x.time=true

theorem ready_iff (r b) : ready r b=true ↔ Later r b := by
  unfold ready Later
  cases h : r.facts.discovered <;>
    simp [h,Trace.ordered_iff,List.all_eq_true,Option.any]

def inspect (r : Case) (v : Clock) : Option (Bond × List Nat) := do
  let (b,a) ← check r
  if a=.general ⟨314,0⟩ ∧ ready r b then
    some (b,deadlines b v Date.regular r.facts.cutoff (seen r b))
  else none

theorem report_iff (r v b xs) : inspect r v=some (b,xs) ↔
    Rescue.Earned r.facts b ∧ Gap b r.facts.cutoff r.rules ∧ Later r b ∧
    deadlines b v Date.regular r.facts.cutoff (seen r b)=xs := by
  simp only [inspect,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨u,l⟩,h,y⟩
    split at y
    · rename_i take
      obtain ⟨a,m⟩ := take
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj y)
      change l = .general ⟨314,0⟩ at a
      rw [a] at h
      exact ⟨((check_iff ..).mp h).1,((check_iff ..).mp h).2,(ready_iff ..).mp m,rfl⟩
    · contradiction
  rintro ⟨h,g,k,rfl⟩
  refine ⟨(b,.general ⟨314,0⟩),(check_iff ..).mpr ⟨h,g⟩,?_⟩
  simp [(ready_iff ..).mpr k]

theorem day_iff (r v b n) :
    (∃ xs, inspect r v=some (b,xs) ∧ n∈xs) ↔
    Rescue.Earned r.facts b ∧ Gap b r.facts.cutoff r.rules ∧ Later r b ∧
    ∃ t, Begun b v Date.regular r.facts.cutoff (seen r b) t ∧ t.day+7=n := by
  have len : grace Date.regular=7 := rfl
  rw [←len,←deadlines_iff]
  constructor
  · rintro ⟨xs,h,k⟩
    obtain ⟨a,g,l,rfl⟩ := (report_iff ..).mp h
    exact ⟨a,g,l,k⟩
  rintro ⟨a,g,l,k⟩
  exact ⟨_,(report_iff ..).mpr ⟨a,g,l,rfl⟩,k⟩

theorem oneDay {r v b xs} (ok : inspect r v=some (b,xs)) : xs.length≤1 := by
  rw [←((report_iff ..).mp ok).2.2.2]
  exact atMostOne ..

theorem notEarned {r v} (no : ∀ b, ¬ Rescue.Earned r.facts b) : inspect r v=none := by
  cases h : inspect r v with
  | none => rfl
  | some pair =>
    obtain ⟨b,xs⟩ := pair
    exact (no b ((report_iff ..).mp h).1).elim
end Dogma.Priority.AnyTime.Reward
