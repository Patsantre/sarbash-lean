import Dogma.GuaranteeScrutiny



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Scrutiny
open Review (Appearance Inquiry selected uniquePaper sound lastDate)
open Maturity (File inquiry)
abbrev Truth := Appearance → Option Bool
def update (q : Truth) (a : Appearance) := {a with actual:=q a}
def switch (q : Truth) (x : File) := {x with stamps:=x.stamps.map (update q)}

private theorem count (q : Truth) (P : Appearance → Bool) (h : ∀ a, P (update q a)=P a)
    (xs : List Appearance) :
    ((xs.map (update q)).filter P).length=(xs.filter P).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases y : P a <;> simp [List.filter,h,y,ih]

private theorem every (q : Truth) (P : Appearance → Bool) (h : ∀ a, P (update q a)=P a)
    (xs : List Appearance) :
    (xs.map (update q)).all P=xs.all P ∧ (xs.map (update q)).any P=xs.any P := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => simp [List.all,List.any,h,ih.1,ih.2]

theorem stamp (q x f v k) :
    uniquePaper (inquiry (switch q x)) f v k=uniquePaper (inquiry x) f v k := by
  let P := fun a => selected v f a && a.exhibit==k
  let D := fun a => !P a || decide (a.dated≤lastDate (inquiry x) f v)
  have h := count q P (fun _ => rfl) x.stamps
  have j := (every q D (fun _ => rfl) x.stamps).1
  unfold uniquePaper
  cases v <;> simp only [P,D,inquiry,switch,lastDate] at h j ⊢ <;> simp only [h,j]

theorem inspection (q x f) :
    Unified.fullFile (inquiry (switch q x)) f=Unified.fullFile (inquiry x) f := by
  have u (k : Key) := (every q
    (fun a => selected .demand f a && a.exhibit==k && sound x.copy.sent.since a)
    (fun _ => rfl) x.stamps).2
  unfold Unified.fullFile
  simp only [stamp]
  simp only [inquiry,switch,u]

theorem independent (q x) : reasons (switch q x)=reasons x := by
  have e : (switch q x).request=x.request := rfl
  have a : known (switch q x)=known x := by
    unfold known
    simp only [e,stamp]
    rfl
  have b : attached (switch q x)=attached x := by
    unfold attached
    rw [e,inspection]
    rfl
  have c : issues (switch q x)=issues x := by
    unfold issues
    rw [b]
    rfl
  simp only [reasons,a,c]
end Dogma.Guarantee.Pause.Scrutiny
