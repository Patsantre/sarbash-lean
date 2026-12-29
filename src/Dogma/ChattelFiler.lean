import Dogma.ChattelLinkedOrder


set_option autoImplicit false
namespace Dogma.Redress.Chattel.PersonOrder.Linked.ByPerson

inductive Scope where | rights | persons | everyone deriving DecidableEq, Repr

def circle (a : Scope) (xs : List Claim) (js : List Scene) :=
  match a with
  | .rights => pool xs js
  | .persons => xs.filter fun x =>
      (pool xs js).any fun y => y.debt.creditor == x.debt.creditor
  | .everyone => xs

theorem inCircle (xs js x) :
    x ∈ circle .persons xs js ↔ x ∈ xs ∧
      ∃ s ∈ js, ∃ y, First xs (time s) y ∧ y.debt.creditor=x.debt.creditor := by
  simp only [circle,List.mem_filter,List.any_eq_true,beq_iff_eq,member]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,⟨s,h,f⟩,m⟩
    exact ⟨s,h,y,f,m⟩
  · rintro ⟨s,h,y,f,m⟩
    exact ⟨y,⟨s,h,f⟩,m⟩

def elect (a : Scope) (k : ProofState) (xs : List Claim) (js : List Scene) :=
  match leader (pool xs js) with
  | some p => some (p,Why.creation)
  | none => if k=ProofState.impossible then
      (leader (filedFirst (circle a xs js))).map (fun p => (p,Why.suit)) else none

theorem firstRight (a k xs js p) : elect a k xs js=some (p,.creation) ↔
    pool xs js≠[] ∧ ∀ s ∈ js, ∀ x, First xs (time s) x → x.debt.creditor=p := by
  have h : elect a k xs js=some (p,.creation) ↔ leader (pool xs js)=some p := by
    cases e : leader (pool xs js) <;> cases k <;>
      cases w : leader (filedFirst (circle a xs js)) <;> simp [elect,e,w]
  rw [h,same,sole]
  apply and_congr_right
  intro _
  constructor
  · intro h s m x n
    exact h x ((member ..).mpr ⟨s,m,n⟩)
  · intro h x m
    obtain ⟨s,t,f⟩ := (member ..).mp m
    exact h s t x f

theorem firstAction (a k xs js p) : elect a k xs js=some (p,.suit) ↔
    (∀ q, only (pool xs js) q=false) ∧ k=.impossible ∧
    filedFirst (circle a xs js)≠[] ∧
    ∀ x ∈ filedFirst (circle a xs js), x.debt.creditor=p := by
  have u : (∀ q, only (pool xs js) q=false) ↔ leader (pool xs js)=none := by
    simp only [← Bool.not_eq_true,←same]
    cases leader (pool xs js) <;> simp
  rw [u,←sole,←same]
  cases e : leader (pool xs js) <;> cases k <;>
    cases w : leader (filedFirst (circle a xs js)) <;> simp [elect,e,w]

theorem linked (k xs js p) (win : elect .persons k xs js=some (p,.suit)) :
    ∃ x ∈ xs, x.debt.creditor=p ∧
      (∃ s ∈ js, ∃ y, First xs (time s) y ∧ y.debt.creditor=p) ∧
      ∃ t, x.filed=some t ∧
        ∀ c ∈ circle .persons xs js, ∀ u, c.filed=some u → t.through u=true := by
  obtain ⟨_,_,n,v⟩ := (firstAction ..).mp win
  cases e : filedFirst (circle .persons xs js) with
  | nil => exact False.elim (n e)
  | cons x tail =>
    have b : x ∈ filedFirst (circle .persons xs js) := by simp [e]
    obtain ⟨m,d⟩ := (suit ..).mp b
    obtain ⟨w,s,h,y,j,u⟩ := (inCircle ..).mp m
    exact ⟨x,w,v x b,⟨s,h,y,j,u.trans (v x b)⟩,d⟩

def enter (a : Scope) (r : Circle) (m : Timeliness) (k : ProofState)
    (f : File) (xs : List Claim) (js : List Scene) (sealedList : Bool) :=
  if xs.all (calendar r f) && regular f xs && (xs.filter (live f)).all (dateAllowed m f) &&
     guard (field r f xs) js sealedList
  then elect a k (field r f xs) js else none

theorem admits (a r m k f xs js b p w) : enter a r m k f xs js b=some (p,w) ↔
    (∀ y ∈ xs, calendar r f y=true) ∧ Many.Distinct (xs.map (fun y => y.debt.key)) ∧
    (∀ y ∈ xs, dates f y=true) ∧ (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧
    b=true ∧ js≠[] ∧ (∀ s ∈ js, valid (field r f xs) s=true) ∧
    elect a k (field r f xs) js=some (p,w) := by
  have gate (u : Bool) (z : Option (Person × Why)) :
      (if u then z else none)=some (p,w) ↔ u=true ∧ z=some (p,w) := by cases u <;> simp
  unfold enter
  rw [gate]
  cases js <;> simp [regular,Many.distinct_iff,List.all_eq_true,List.mem_filter,live_iff,
    guard,List.isEmpty,and_assoc]

theorem old (r m k f xs js b) :
    enter .rights r m k f xs js b=Linked.general .possible r m k f xs js b ∧
    enter .everyone r m k f xs js b=Linked.general .everyone r m k f xs js b := by
  constructor <;> rfl
end Dogma.Redress.Chattel.PersonOrder.Linked.ByPerson
