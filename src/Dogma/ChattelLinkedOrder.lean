import Dogma.ChattelLinked
set_option autoImplicit false
namespace Dogma.Redress.Chattel.PersonOrder.Linked
open Price.Queue.First (Reach)
def compareOn (a : Reach) (xs ys : List Claim) :=
  match a with | .possible => ys | .everyone => xs

def choose (a : Reach) (k : ProofState) (xs : List Claim) (js : List Scene) :=
  let ps := pool xs js
  match leader ps with
  | some p => some (p,Why.creation)
  | none => if k=ProofState.impossible then
      (leader (filedFirst (compareOn a xs ps))).map (fun p => (p,Why.suit)) else none

theorem eldest (a k xs js p) : choose a k xs js=some (p,.creation) ↔
    pool xs js≠[] ∧ ∀ s ∈ js, ∀ x, First xs (time s) x → x.debt.creditor=p := by
  have u : choose a k xs js=some (p,.creation) ↔ leader (pool xs js)=some p := by
    cases e : leader (pool xs js) <;> cases k <;>
      cases w : leader (filedFirst (compareOn a xs (pool xs js))) <;> simp [choose,e,w]
  rw [u,same,sole]
  apply and_congr_right
  intro _
  constructor
  · intro h s m x n
    exact h x ((member ..).mpr ⟨s,m,n⟩)
  · intro h x m
    obtain ⟨s,t,f⟩ := (member ..).mp m
    exact h s t x f

theorem earliestSuit (a k xs js p) : choose a k xs js=some (p,.suit) ↔
    (∀ q, only (pool xs js) q=false) ∧ k=.impossible ∧
    only (filedFirst (compareOn a xs (pool xs js))) p=true := by
  have u : (∀ q, only (pool xs js) q=false) ↔ leader (pool xs js)=none := by
    simp only [← Bool.not_eq_true,←same]
    cases leader (pool xs js) <;> simp
  rw [u,←same]
  cases e : leader (pool xs js) <;> cases k <;>
    cases w : leader (filedFirst (compareOn a xs (pool xs js))) <;> simp [choose,e,w]

theorem narrow (k xs js p) (w : choose .possible k xs js=some (p,.suit)) :
    ∃ s ∈ js, ∃ x, First xs (time s) x ∧ x.debt.creditor=p ∧
      ∃ t, x.filed=some t ∧ ∀ y ∈ pool xs js, ∀ u, y.filed=some u → t.through u=true := by
  have h : only (filedFirst (pool xs js)) p=true := ((earliestSuit ..).mp w).2.2
  obtain ⟨n,v⟩ := (sole ..).mp h
  cases e : filedFirst (pool xs js) with
  | nil => exact False.elim (n e)
  | cons x tail =>
    have b : x ∈ filedFirst (pool xs js) := by simp [e]
    have q := (suit ..).mp b
    obtain ⟨s,t,y⟩ := (member ..).mp q.1
    exact ⟨s,t,x,y,v x b,q.2⟩

def guard (xs : List Claim) (js : List Scene) (sealedList : Bool) :=
  sealedList && !js.isEmpty && js.all (valid xs)

def general (a : Reach) (r : Circle) (m : Timeliness) (k : ProofState)
    (f : File) (xs : List Claim) (js : List Scene) (sealedList : Bool) :=
  if xs.all (calendar r f) && regular f xs && (xs.filter (live f)).all (dateAllowed m f) &&
     guard (field r f xs) js sealedList
  then choose a k (field r f xs) js else none

theorem byClaim (a r m k f xs js b p w) : general a r m k f xs js b=some (p,w) ↔
    (∀ y ∈ xs, calendar r f y=true) ∧ Many.Distinct (xs.map (fun y => y.debt.key)) ∧
    (∀ y ∈ xs, dates f y=true) ∧ (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧
    b=true ∧ js≠[] ∧ (∀ s ∈ js, valid (field r f xs) s=true) ∧
    choose a k (field r f xs) js=some (p,w) := by
  have gate (u : Bool) (z : Option (Person × Why)) :
      (if u then z else none)=some (p,w) ↔ u=true ∧ z=some (p,w) := by cases u <;> simp
  unfold general
  rw [gate]
  cases js <;> simp [regular,Many.distinct_iff,List.all_eq_true,List.mem_filter,live_iff,
    guard,List.isEmpty,and_assoc]
end Dogma.Redress.Chattel.PersonOrder.Linked
