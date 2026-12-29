import Dogma.DamagesComplete
import Dogma.LawConsistent
set_option autoImplicit false
namespace Dogma.Overdue.Overlap
open Injury.Selection (Event Lock)




def consistent (t : Event) (c s : Moment) (xs : List (Item Plea))
    (x : Option Clause) (f : Option Fine) :=
  Foreign.money t.obligation.object && t.obligation.conduct==Mode.doAct &&
  t.obligation.creditor != t.obligation.debtor && Trace.ordered xs && t.stamp.through c && c.through s &&
  x.all (fun a => a.applicable != Evidence.conflict) &&
  f.all (fun b => b.effective != Evidence.conflict) &&
  Injury.Selection.accepts s (xs.map encode)

def Admits (t : Event) (c s : Moment) (xs : List (Item Plea))
    (x : Option Clause) (f : Option Fine) :=
  (∃ k, t.obligation.object=.money k) ∧ t.obligation.conduct=.doAct ∧
  t.obligation.creditor≠t.obligation.debtor ∧ Trace.Admissible xs ∧
  t.stamp.through c=true ∧ c.through s=true ∧
  (∀ a, x=some a → ∃ b, a.applicable.allows b=true) ∧
  (∀ a, f=some a → ∃ b, a.effective.allows b=true) ∧
  (∃ r, Injury.Selection.BasisFor s (xs.map encode) r)

theorem consistent_iff (t c s xs x f) : consistent t c s xs x f=true ↔ Admits t c s xs x f := by
  cases x <;> cases f <;>
    simp [consistent,Admits,Foreign.money_iff,Trace.ordered_iff,Option.all,
      Injury.Selection.existsFirst,← Injury.Selection.fill,and_assoc]

def outcomes : List Rule := [.interest,.penalty,.both,.option,.openIssue]

def possibilities (rs : List Rule) := outcomes.filter (fun r => decide (r ∈ rs))

theorem retained (rs r) : r ∈ possibilities rs ↔ r ∈ rs := by
  have one : r ∈ outcomes := by cases r <;> decide
  simp [possibilities,List.mem_filter,one]

theorem once (rs) : Many.Distinct (possibilities rs) := by
  have keep (xs : List Rule) (h : Many.Distinct xs) (f : Rule → Bool) :
      Many.Distinct (xs.filter f) := by
    induction h with
    | nil => exact .nil
    | @cons y ys k _ ih =>
      cases w : f y
      · simpa [List.filter_cons,w] using ih
      simp [List.filter_cons,w]
      exact .cons (fun p => k ((List.mem_filter ..).mp p).1) ih
  exact keep outcomes ((Many.distinct_iff ..).mp (by decide)) _

def remedies (t : Event) (v : Lock) (c s : Moment) (xs : List (Item Plea)) x f :=
  if consistent t c s xs x f then some (possibilities (plans t v c s xs x f)) else none

theorem result_iff (t v c s xs x f ys) :
    remedies t v c s xs x f=some ys ↔
    Admits t c s xs x f ∧ possibilities (plans t v c s xs x f)=ys := by
  simp [remedies,consistent_iff]

theorem explains (t v c s xs x f ys r) (h : remedies t v c s xs x f=some ys) :
    r ∈ ys ↔ ∃ w ∈ choices t .book x f, r ∈ select t v c s xs w := by
  obtain ⟨⟨_,_,_,a,b,d,_⟩,rfl⟩ := (result_iff ..).mp h
  simp [retained,can,a,b,d]

theorem represented (t v c s xs x f ys r) (h : remedies t v c s xs x f=some ys)
    (k : r ∈ choices t .book x f) :
    ∃ o ∈ ys, o ∈ select t v c s xs r := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,all⟩,_⟩ := (result_iff ..).mp h
  have pass : Injury.Selection.accepts s (statements t xs)=true := by
    have ok := (Injury.Selection.existsFirst ..).mpr all
    simp only [Injury.Selection.accepts,List.all_eq_true] at ok ⊢
    intro e mem
    obtain ⟨y,w,rfl⟩ := List.mem_map.mp mem
    exact ok _ (List.mem_map.mpr ⟨y,((List.mem_filter ..).mp w).1,rfl⟩)
  have ex : ∃ o, o ∈ select t v c s xs r := by
    cases r with
    | option =>
      obtain ⟨j,q⟩ := Injury.Selection.neverLost v t c s _ pass .alternative
      exact ⟨_,List.mem_map.mpr ⟨j,q,rfl⟩⟩
    | _ => exact ⟨_,List.mem_cons_self _ _⟩
  obtain ⟨o,q⟩ := ex
  exact ⟨o,(explains _ _ _ _ _ _ _ _ o h).mpr ⟨r,k,q⟩,q⟩

theorem supported (t x f) (hx : ∀ a, x=some a → ∃ b, a.applicable.allows b=true)
    (hf : ∀ a, f=some a → ∃ b, a.effective.allows b=true) :
    ∃ r, r ∈ choices t .book x f := by
  have changeOne : ∃ r, r ∈ change t .book x := by
    cases x with
    | none => exact ⟨_,List.mem_cons_self _ _⟩
    | some a =>
      cases g : decide (a.event=t)
      · have z := of_decide_eq_false g
        simp [change,z]
      have z := of_decide_eq_true g
      obtain ⟨b,h⟩ := hx a rfl
      simp only [change,if_pos z]
      exact ⟨_,List.mem_map.mpr ⟨b,(Evidence.option_iff ..).mpr h,rfl⟩⟩
  cases f with
  | none => exact ⟨_,List.mem_cons_self _ _⟩
  | some a =>
    by_cases z : a.event=t
    · obtain ⟨b,h⟩ := hf a rfl
      simp only [choices,if_pos z,Joint.collect]
      have ex : ∃ r, r ∈ (if b then applyRule t .book x a else [.interest]) := by
        cases b
        · exact ⟨_,List.mem_cons_self _ _⟩
        cases q : a.source <;> simp [applyRule,q,changeOne]
      obtain ⟨r,u⟩ := ex
      exact ⟨r,b,(Evidence.option_iff ..).mpr h,u⟩
    simp [choices,z]

theorem nonvacuous (t v c s xs x f ys) (h : remedies t v c s xs x f=some ys) :
    ys≠[] ∧ Many.Distinct ys := by
  obtain ⟨⟨_,_,_,_,_,_,xok,fok,_⟩,rfl⟩ := (result_iff ..).mp h
  obtain ⟨r,w⟩ := supported t x f xok fok
  obtain ⟨o,g,_⟩ := represented _ _ _ _ _ _ _ _ r h w
  refine ⟨?_,once _⟩
  intro e; rw [e] at g; cases g

namespace Trials
def optionsFor (p q : Evidence) :=
  remedies t .request cut cut [filed] (some {condition .choose with applicable:=p})
    (some {fine with effective:=q})

theorem duplicates :
    plans t .request cut cut [filed] (some {condition .choose with applicable:=.unknown})
      (some fine)=[.penalty,.penalty] ∧
    optionsFor .unknown .yes=some [.penalty] ∧
    optionsFor .yes .unknown=some [.interest,.penalty] ∧
    plans t .request cut cut [filed] (some {condition .choose with applicable:=.conflict})
      (some {fine with effective:=.unknown})=[.interest] ∧
    optionsFor .conflict .unknown=none ∧ optionsFor .yes .conflict=none ∧
    remedies t .request cut cut [filed,filed] none none=none ∧
    remedies t .request cut cut [{filed with what:={filed.what with accepted:=.conflict}}] none none=none ∧
    remedies t .request cut cut [] none none=some [.interest] ∧
    remedies {t with obligation:={t.obligation with conduct:=.abstain}}
      .request cut cut [] none none=none ∧
    remedies {t with obligation:={t.obligation with object:=.thing 1}}
      .request cut cut [] none none=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Overdue.Overlap
