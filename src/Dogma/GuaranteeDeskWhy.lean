import Dogma.GuaranteeDeskList



set_option autoImplicit false
namespace Dogma.Guarantee.Desk
open Pause (Reason Force)
def checks (x : Case) : Reason → Check
  | .request => if resolved x then some (matched x) else none
  | .annex => if resolved x then audit x else none
  | .late =>
    if resolved x then onTime x
    else if timed x (main x)=some false then some false else none
def answer (x : Case) (r : Reason) := if entry x then checks x r else none
def all : List Reason := [.request,.annex,.late]
def defects (x : Case) := all.filter (fun r => answer x r==some false)
def pending (x : Case) := all.filter (fun r => (answer x r).isNone)
def refuse (x : Case) (v : Force) := v==.command && !(defects x).isEmpty
def clean (x : Case) := (pending x).isEmpty && (defects x).isEmpty
theorem every (r : Reason) : r ∈ all := by cases r <;> simp [all]
theorem reason (x r) : r ∈ defects x ↔ entry x=true ∧ checks x r=some false := by
  cases h : entry x <;> simp [defects,List.mem_filter,every,answer,h]
theorem incomplete (x r) : r ∈ pending x ↔ answer x r=none := by
  simp [pending,List.mem_filter,every]
  cases answer x r <;> simp [Option.isNone]
theorem must (x v) : refuse x v=true ↔
    v=.command ∧ entry x=true ∧ ∃ r, checks x r=some false := by
  have p : (!(defects x).isEmpty)=true ↔ ∃ r, r ∈ defects x := by
    cases defects x with
    | nil => simp [List.isEmpty]
    | cons r rs => exact ⟨fun _ => ⟨r,by simp⟩,fun _ => rfl⟩
  rw [refuse,Bool.and_eq_true,p]
  simp only [beq_iff_eq,reason,← exists_and_left]
theorem missed (x : Case) (e : entry x=true) (t : timed x (main x)=some false) :
    .late ∈ defects x ∧ refuse x .command=true := by
  have b : checks x .late=some false := by
    simp only [checks]
    split
    · exact (delay x).mpr ⟨main x,by simp [packets],t⟩
    · simp [t]
  exact ⟨(reason ..).mpr ⟨e,b⟩,(must ..).mpr ⟨rfl,e,.late,b⟩⟩
theorem clear_iff (x) : clean x=true ↔ ∀ r, answer x r=some true := by
  have empty (l : List Reason) : l.isEmpty=true ↔ ∀ r, r ∉ l := by
    cases l with
    | nil => simp [List.isEmpty]
    | cons y ys => exact ⟨fun h => False.elim (by cases h),fun h => False.elim (h y (by simp))⟩
  rw [clean,Bool.and_eq_true,empty,empty]
  have b (r : Reason) : r ∈ defects x ↔ answer x r=some false := by
    simp [defects,List.mem_filter,every]
  simp only [incomplete,b]
  constructor
  · rintro ⟨a,c⟩ r
    specialize a r
    specialize c r
    cases h : answer x r with
    | none => contradiction
    | some j => cases j <;> simp_all
  · intro p; simp [p]
theorem clear (x : Case) : clean x=true ↔
    entry x=true ∧ resolved x=true ∧ matched x=true ∧
    covered x=some true ∧ relevant x=true ∧
    (∀ r ∈ rows x, Visible x r) ∧ ∀ p ∈ packets x, timed x p=some true := by
  rw [clear_iff]
  have threeWays (p : Reason → Prop) : (∀ r, p r) ↔
      p .request ∧ p .annex ∧ p .late := by
    exact ⟨fun h => ⟨h _,h _,h _⟩, fun ⟨a,b,c⟩ r =>
      match r with | .request => a | .annex => b | .late => c⟩
  rw [threeWays]
  cases a : entry x <;> cases b : resolved x <;>
    simp [answer,checks,a,b,audited,timely,and_assoc]
def changeTruth (x : Case) (q : Review.Appearance → Option Bool) : Case :=
  {x with file:={x.file with stamps:=x.file.stamps.map (fun a => {a with actual:=q a})}}
theorem sameSeen (x q) : visible (changeTruth x q)=visible x := by
  unfold visible
  change List.map _ (List.filter (Review.selected .demand (request x))
    (x.file.stamps.map (fun a => {a with actual:=q a})))=_
  generalize x.file.stamps=xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e : Review.selected .demand (request x) {a with actual:=q a} =
        Review.selected .demand (request x) a := rfl
    cases d : Review.selected .demand (request x) a <;>
      simp [List.filter,e,d,ih]
theorem stable (x q r) : answer (changeTruth x q) r=answer x r := by
  have f : face (changeTruth x q)=face x := by
    funext a
    have eq : matchesRow (changeTruth x q) a=matchesRow x a := by
      simp only [matchesRow,sameSeen]
    unfold face
    rw [eq]
    rfl
  have j : observed (changeTruth x q)=observed x := by
    funext a
    simp only [observed,f]
  have k : relevant (changeTruth x q)=relevant x := by
    simp only [relevant,sameSeen]
    rfl
  have i : audit (changeTruth x q)=audit x := by
    simp only [audit,j,k]
    rfl
  cases r with
  | request => rfl
  | annex => simp only [answer,checks,i]; rfl
  | late => rfl
end Dogma.Guarantee.Desk
