import Dogma.ExternalOnePaper


set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Guarantee.ExternalThree.OnePaper
open Autonomy.Pleas (Plea observed)
open Pause (Reason)

def path (i : File) (e : Terms) : Option (Option Bond × List Reason × Bool) := do
  let d ← standing i e
  let rs ← review i e
  let p ← period i
  some (d,rs,p)

theorem path_iff (i e d rs p) : path i e=some (d,rs,p) ↔
    Stock i e d ∧ Examined i e rs ∧ Timing i p := by
  rw [←stock_iff,←review_iff,←period_iff]
  simp [path,Option.bind_eq_some,and_assoc]
  constructor
  · rintro ⟨_,a,_,c,_,h,rfl,rfl,rfl⟩; exact ⟨a,c,h⟩
  · rintro ⟨a,c,h⟩; exact ⟨_,a,_,c,_,h,rfl,rfl,rfl⟩

def evaluate (i : File) (e : Terms) (xs : List Plea) : List Finding :=
  match path i e with
  | none => []
  | some (d,rs,p) =>
    (Autonomy.Pleas.Scope.answer (sheet i e) xs (room i)).map fun z =>
      ⟨d,rs,p,z.1,decideCall i d rs p z.1 z.2⟩
def report (i : File) (e : Terms) (w : World) :=
  (w.audit (text i) i.cut, evaluate i e (pleas i w))

def Permitted (i : File) (e : Terms) (xs : List Plea) (z : Finding) :=
  Stock i e z.debt ∧ Examined i e z.defects ∧ Timing i z.held ∧
  Failure (extra i e) xs z.failed ∧ Response i z.debt z.defects z.held z.failed z.action

theorem evaluate_iff (i e xs z) : z ∈ evaluate i e xs ↔ Permitted i e xs z := by
  obtain ⟨d,rs,p,b,r⟩ := z
  simp only [Permitted,←response_iff]
  have spec : (Stock i e d ∧ Examined i e rs ∧ Timing i p ∧
      Failure (extra i e) xs b ∧ decideCall i d rs p b (if b then 0 else room i)=r) ↔
      path i e=some (d,rs,p) ∧ Failure (extra i e) xs b ∧
      decideCall i d rs p b (if b then 0 else room i)=r := by
    rw [path_iff]; simp only [and_assoc]
  rw [spec]
  unfold evaluate
  cases h : path i e with
  | none => simp
  | some a =>
    obtain ⟨d',rs',p'⟩ := a
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨c,n⟩,m,e⟩
      cases e
      obtain ⟨v,rfl⟩ := (failure_iff ..).mp m
      exact ⟨rfl,v,rfl⟩
    · rintro ⟨e,v,rfl⟩
      cases e
      exact ⟨(b,if b then 0 else room i),(failure_iff ..).mpr ⟨v,rfl⟩,rfl⟩

theorem hasPaper {i e w z} (h : z ∈ (report i e w).2) :
    Signed i (extra i e) ∧ ∀ g t, Settlement.amount g t (text i).quantity=i.current.face := by
  have st := ((evaluate_iff ..).mp h).1
  have origin : Formed i e := by
    cases a : z.debt with
    | none => rw [a,Stock] at st; exact st.1
    | some b => rw [a,Stock] at st; exact st.1.1
  have c := certificate origin
  exact ⟨c.1,c.2.2.2.2.1⟩

theorem debt_iff (i e w b) (r : ∃ rs, Examined i e rs)
    (t : ∃ p, Timing i p) (f : ∃ a, Failure (extra i e) (pleas i w) a) :
    (∃ z ∈ (report i e w).2, z.debt=some b) ↔
    Live i e ∧ b=obligation i (i.current.face-received i) := by
  constructor
  · rintro ⟨z,m,h⟩
    have a := ((evaluate_iff ..).mp m).1
    rwa [h,Stock] at a
  · intro live
    obtain ⟨rs,rs'⟩ := r
    obtain ⟨p,p'⟩ := t
    obtain ⟨a,a'⟩ := f
    let q := decideCall i (some b) rs p a (if a then 0 else room i)
    exact ⟨⟨some b,rs,p,a,q⟩,(evaluate_iff ..).mpr
      ⟨live,rs',p',a',(response_iff ..).mp rfl⟩,rfl⟩

theorem unchanged (i : File) (e : Terms) (xs ys : List Plea)
    (facts : ∀ k ∈ e.conditions, ∀ b, observed xs k b=observed ys k b) :
    evaluate i e xs=evaluate i e ys := by
  have a : Autonomy.Pleas.Scope.answer (sheet i e) xs (room i) =
      Autonomy.Pleas.Scope.answer (sheet i e) ys (room i) := by
    have test (d ps b) :
        Autonomy.Pleas.possible .text d (Autonomy.Pleas.Scope.file d ps) b=true ↔
        (b,if b then 0 else room i) ∈ Autonomy.Pleas.Scope.answer d ps (room i) := by
      simp only [Autonomy.Pleas.possible_iff,Autonomy.Pleas.Scope.answer,
        Autonomy.Pleas.results,and_true]
    have eq (b) := (test (sheet i e) xs b).trans
      ((Autonomy.Pleas.Scope.independent (sheet i e) (sheet i e)
        xs ys (room i) b _ rfl facts).trans (test (sheet i e) ys b).symm)
    have eq' := funext fun b => Bool.eq_iff_iff.mpr (eq b)
    unfold Autonomy.Pleas.Scope.answer Autonomy.Pleas.resolutions
    exact congrArg (fun f => ([false,true].filter f).map (fun b => (b,if b then 0 else room i))) eq'
  unfold evaluate
  rw [a]

theorem bareReference (i : File) (refs : List Deal) (w v : World) :
    (report i ⟨refs,[]⟩ w).2=(report i ⟨refs,[]⟩ v).2 :=
  unchanged i _ _ _ (by simp)

theorem replace_three (i e w v)
    (a : ∀ p ∈ external i w, p.key ∉ Terms.conditions e)
    (b : ∀ p ∈ external i v, p.key ∉ Terms.conditions e)
    (own : w.statements=v.statements) : (report i e w).2=(report i e v).2 := by
  have split (x) : pleas i x=external i x ++ x.statements := by
    simp only [external,pleas,World.pleas,List.append_nil]
  apply unchanged
  intro k m z
  rw [split w,split v,apart _ _ _ a _ m,apart _ _ _ b _ m,own]
end Dogma.Guarantee.ExternalThree.OnePaper
