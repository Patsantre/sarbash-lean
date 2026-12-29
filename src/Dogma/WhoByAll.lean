import Dogma.WhoByChoiceTests



set_option autoImplicit false
namespace Dogma.Plural.Formation.Originating

def unanimous (cs : List Case) (d k : Person) : Option (Bool × Bool) := do
  let c ← cs.head?
  let pair := response c d k
  if cs.all (fun b => eligible b && response b d k == pair) then some pair else none

theorem unanimous_iff (cs d k r) : unanimous cs d k = some r ↔
    cs ≠ [] ∧ ∀ c ∈ cs, eligible c = true ∧ response c d k = r := by
  cases cs with
  | nil => simp [unanimous]
  | cons a xs =>
    by_cases e : response a d k = r
    · subst r
      simp [unanimous,List.all_eq_true,and_assoc]
    · simp [unanimous,e,and_assoc]

theorem common_answer (cs d k x y) : unanimous cs d k = some (x,y) ↔
    cs ≠ [] ∧ ∀ c ∈ cs, Proper c.facts c.law ∧ Proper c.facts c.offer ∧
      (x=true ↔ Occurs (assess c).imposed d k) ∧ (y=true ↔ Occurs (assess c).chosen d k) := by
  rw [unanimous_iff]
  have cond (c) : eligible c = true ↔ Proper c.facts c.law ∧ Proper c.facts c.offer := by
    simp [eligible,proper_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h c m
    obtain ⟨p,q⟩ := h c m
    obtain ⟨a,b⟩ := (cond c).mp p
    have t := sources p d k
    rw [q] at t
    exact ⟨a,b,t⟩
  · intro h c m
    obtain ⟨a,b,u,v⟩ := h c m
    have p := (cond c).mpr ⟨a,b⟩
    obtain ⟨p1,p2⟩ := sources p d k
    exact ⟨p,Prod.ext (Bool.eq_iff_iff.mpr (p1.trans u.symm))
      (Bool.eq_iff_iff.mpr (p2.trans v.symm))⟩

open Trials (ok incomplete situation draft mixed other)
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000
theorem missingParty :
    unanimous [] 11 20 = none ∧
    unanimous [ok,{draft with facts:={situation with complete:=.unknown}}] 11 20 = none ∧
    unanimous [ok,mixed] 11 20 = none ∧
    unanimous [draft,incomplete] 11 20 = some (true,false) ∧
    unanimous [ok,other] 10 20 = some (true,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.Formation.Originating
