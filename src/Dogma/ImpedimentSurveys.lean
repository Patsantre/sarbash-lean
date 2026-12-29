import Dogma.ImpedimentJoin



set_option autoImplicit false
namespace Dogma.Impediment.Surveys
inductive RouteStatus where
  | possible | missing | legalQuestion | temporary | physicalLoss
  deriving Repr, DecidableEq

def physical (s : Survey) (x : Route) := fits s.duty s.personal {x with legal:=true}
def examine (s : Survey) :=
  if s.routes.any (fits s.duty s.personal) then RouteStatus.possible
  else if !s.complete then .missing
  else if s.routes.any (physical s) then .legalQuestion
  else if s.permanent then .physicalLoss else .temporary

theorem forbidden (s : Survey) : examine s=.legalQuestion ↔
    (¬∃ x ∈ s.routes, Meets s.duty s.personal x) ∧ s.complete=true ∧
    ∃ x ∈ s.routes, Meets s.duty s.personal {x with legal:=true} := by
  unfold examine
  have k : (∃ x ∈ s.routes, Meets s.duty s.personal {x with legal:=true}) ↔
      s.routes.any (physical s)=true := by simp [List.any_eq_true,physical,means]
  rw [k]
  simp only [← means,← List.any_eq_true]
  cases s.routes.any (fits s.duty s.personal) <;> cases s.complete <;>
    cases s.routes.any (physical s) <;>
    cases s.permanent <;> decide

theorem can (s : Survey) : examine s=.possible ↔ ∃ x ∈ s.routes, Meets s.duty s.personal x := by
  unfold examine
  simp only [← means,← List.any_eq_true]
  cases s.routes.any (fits s.duty s.personal) <;> cases s.complete <;>
    cases s.routes.any (physical s) <;> cases s.permanent <;> decide

theorem lost (s : Survey) : examine s=.physicalLoss ↔
    s.complete=true ∧ s.permanent=true ∧
    ¬∃ x ∈ s.routes, Meets s.duty s.personal {x with legal:=true} := by
  unfold examine
  have a : s.routes.any (fits s.duty s.personal)=true → s.routes.any (physical s)=true := by
    simp only [List.any_eq_true]
    rintro ⟨x,k,p⟩
    refine ⟨x,k,?_⟩
    simp [physical,fits] at p ⊢
    exact p.1
  change _ ↔ _ ∧ _ ∧ ¬∃ x ∈ s.routes, Meets s.duty s.personal {x with legal:=true}
  have b : (∃ x ∈ s.routes, Meets s.duty s.personal {x with legal:=true}) ↔
      s.routes.any (physical s)=true := by simp [List.any_eq_true,physical,means]
  rw [b]
  cases k : s.routes.any (fits s.duty s.personal) <;> cases m : s.routes.any (physical s) <;>
    cases s.complete <;> cases s.permanent <;> simp_all

def linked (a b : Survey) (t : Moment) :=
  a.duty==b.duty && a.duty.debtor != a.duty.creditor && a.personal==b.personal &&
  a.duty.conduct==Mode.doAct && a.duty.units==1 && a.date.earlier b.date && b.date.through t

def outcome (r : Reading) (a b : Survey) (t : Moment) (x : Risk) :=
  if linked a b t then
    match examine a with
    | .physicalLoss => some Fate.never
    | .possible | .temporary =>
      match examine b with
      | .possible | .temporary => some .ordinary
      | .physicalLoss => some (settleLoss r x)
      | _ => none
    | _ => none
  else none

theorem initial (r a b t x) : outcome r a b t x=some .never ↔
    linked a b t=true ∧ examine a=.physicalLoss := by
  cases k : linked a b t <;> cases m : examine a <;> cases n : examine b <;>
    simp [outcome,k,m,n,settleLoss]
  all_goals split <;> simp

theorem subsequent (r a b t x) :
    (outcome r a b t x=some .ended ∨ outcome r a b t x=some .noPerformance) ↔
    linked a b t=true ∧ (examine a=.possible ∨ examine a=.temporary) ∧
    examine b=.physicalLoss := by
  cases k : linked a b t <;> cases m : examine a <;> cases n : examine b <;>
    simp [outcome,k,m,n,settleLoss]
  all_goals cases r <;> cases x.debtor <;> cases x.creditor <;> decide

theorem detour (r a b t x) (h : linked a b t=true)
    (q : examine a=.possible ∨ examine a=.temporary)
    (p : Route) (u : Meets b.duty b.personal p) (cost : Nat) :
    outcome r a {b with routes:={p with cost:=cost}::b.routes} t x=some .ordinary := by
  have g : examine {b with routes:={p with cost:=cost}::b.routes}=.possible :=
    (can ..).mpr ⟨_,List.mem_cons_self _ _,u⟩
  have l : linked a {b with routes:={p with cost:=cost}::b.routes} t=true := h
  rcases q with q|q <;> simp [outcome,q,l,g]
end Dogma.Impediment.Surveys
