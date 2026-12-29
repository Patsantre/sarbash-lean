import Dogma.WillCases



set_option autoImplicit false
namespace Dogma.Conditions.Window


def found (recorded : Bool) (full : Evidence) : Evidence :=
  if full == .conflict then .conflict
  else if recorded then .yes
  else if full == .yes then .no else .unknown

theorem possible (recorded full b) : (found recorded full).allows b = true ↔
    full ≠ .conflict ∧ (recorded = true → b = true) ∧ (full = .yes → b = recorded) := by
  cases full <;> cases recorded <;> cases b <;> decide

def allowed (v : Source) (a : Term) :=
  covered v a.changed && a.permitted && a.agreed

def atEnd (v : Source) (a : Term) (xs : List (Item Incident)) (stop t : Moment)
    (full : Evidence) (wanted : Bool) : Option Evidence :=
  if a.effective.through stop && stop.through t && Trace.ordered (through xs stop)
  then some (Evidence.conclude (found (occurred a xs stop) full).options
    (fun event => allowed v a && event == wanted))
  else none

def Present (a : Term) (xs : List (Item Incident)) (stop : Moment) :=
  ∃ e ∈ xs, e.deal = a.deal ∧ e.what = a.content ∧
    a.effective.through e.time = true ∧ e.time.through stop = true

theorem recorded (a xs stop) : occurred a xs stop = true ↔ Present a xs stop := by
  simp [occurred,Present,Moment.inside,List.any_eq_true,and_assoc]

def Covered (v : Source) (a : Term) :=
  (v = .commentary ∨ a.changed = .duty ∨ a.changed = .use ∨ a.changed = .alter ∨
    a.changed = .endRight) ∧ a.permitted = true ∧ a.agreed = true

theorem yesNo (v a xs stop t full wanted b) :
    (∃ e, atEnd v a xs stop t full wanted = some e ∧ e.allows b = true) ↔
    a.effective.through stop = true ∧ stop.through t = true ∧ Trace.Admissible (through xs stop) ∧
    ∃ event, (full ≠ .conflict ∧ (Present a xs stop → event = true) ∧
      (full = .yes → (event = true ↔ Present a xs stop))) ∧
      (Covered v a ∧ event = wanted ↔ b = true) := by
  have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  have fld : ∀ event, (found (occurred a xs stop) full).allows event = true ↔
      (full ≠ .conflict ∧ (Present a xs stop → event = true) ∧
        (full = .yes → (event = true ↔ Present a xs stop))) := by
    intro event
    rw [possible,eq event (occurred a xs stop),recorded]
  have out : ∀ event : Bool, (allowed v a && event == wanted) = b ↔
      (Covered v a ∧ event = wanted ↔ b = true) := by
    intro event
    rw [eq _ b]
    simp [allowed,Covered,catalogue,and_assoc]
  unfold atEnd
  split
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff] at h
    simp [h.1.1,h.1.2,h.2,Evidence.conclude_iff,Evidence.option_iff,fld,out]
  · rename_i h
    simp only [Bool.and_eq_true,Trace.ordered_iff] at h
    exact iff_of_false (by simp) (fun z => h ⟨⟨z.1,z.2.1⟩,z.2.2.1⟩)

theorem positiveAgrees (v a xs stop t)
    (order : Trace.Admissible (through xs stop))
    (start : a.effective.through stop = true) (past : stop.through t = true) :
    atEnd v a xs stop t .yes true = some .yes ↔ supports v a xs stop = true := by
  simp only [atEnd,start,past,(Trace.ordered_iff _).mpr order,Bool.true_and,if_true,supports,
    Bool.and_true]
  change some (Evidence.conclude (found (occurred a xs stop) .yes).options
    (fun event => allowed v a && event == true)) = some .yes ↔
      (allowed v a && occurred a xs stop) = true
  cases occurred a xs stop <;> cases allowed v a <;> decide

open Influence Trials
def bill (c : Change) : Term := ⟨17,⟨1,0⟩,.invoice 20 10 7,c,true,true⟩
def consequence (c : Change) (wanted : Bool) (other : Nat) (act : Bool) :=
  let extra : Item Incident := ⟨2,17,⟨2,1⟩,.external other⟩
  atEnd .quotation (bill c) (extra :: if act then [issued] else []) cut cut .yes wanted ==
    some Evidence.yes

theorem eventTest (c wanted other act) :
    consequence c wanted other act = true ↔ covered .quotation c = true ∧ act = wanted := by
  have h : consequence c wanted other act = consequence c wanted 0 act := by
    cases c <;> cases act <;> cases wanted <;> rfl
  rw [h]
  cases c <;> cases act <;> cases wanted <;> decide

theorem allChanges (c wanted) (h : covered .quotation c = true) :
    classify b 20 .yes [4,6] (consequence c wanted) = some (.absolute 20) := by
  cases c <;> cases wanted <;> first | rfl | contradiction

theorem examples :
    atEnd .quotation (bill .duty) [] cut cut .yes false = some .yes ∧
    atEnd .quotation (bill .duty) [] cut cut .unknown false = some .unknown ∧
    atEnd .quotation (bill .duty) [issued] cut cut .unknown false = some .no ∧
    atEnd .quotation (bill .duty) [] cut ⟨3,9⟩ .yes false = none ∧
    atEnd .quotation (bill .duty) [] cut cut .conflict false = some .conflict ∧
    atEnd .quotation (bill .use) [{issued with time:=cut}] cut cut .yes false = some .no ∧
    atEnd .quotation (bill .use) [{issued with time:=⟨4,1⟩}] cut ⟨4,1⟩ .yes false = some .yes ∧
    atEnd .quotation (bill .alter) [issued] cut cut .yes true = some .yes ∧
    atEnd .quotation (bill .endRight) [] cut cut .yes false = some .yes ∧
    atEnd .quotation (bill .create) [] cut cut .yes false = some .no ∧
    atEnd .commentary (bill .create) [] cut cut .yes false = some .yes := by decide

end Dogma.Conditions.Window
