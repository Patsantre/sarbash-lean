import Dogma.AgencyPosted
import Dogma.RepairAction


set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Redress.Replacement.Repair.Postings
open Agency Agency.Posted Agency.Ledger

def book (f : Recipient.File) (xs : List Leg) (c : Default) :=
  c.q.debt==f.bond && c.history==rows xs && valid f xs &&
    (rows xs).all (c.born.through ·.time)

def Full (f : Recipient.File) (xs : List Leg) (c : Default) :=
  c.q.debt=f.bond ∧ c.history=rows xs ∧ Proven f xs ∧
    ∀ y∈rows xs,c.born.through y.time=true

theorem book_iff (f xs c) : book f xs c=true ↔ Full f xs c := by
  simp [book,Full,valid_iff,List.all_eq_true,and_assoc]

def project (v f xs) (c : Default) := {c with history:=entries v f xs}

def right (v f xs r c j g t) :=
  if book f xs c then some (consider r (project v f xs c) j g t) else none

def award (v f xs r c j g e t) :=
  if book f xs c && EventKeys.disjoint [e] (prior c t) then
    some (opened r (project v f xs c) j g e t)
  else none

theorem remedy_iff (v f xs r c j g t) :
    right v f xs r c j g t=some true ↔ Full f xs c ∧ Proper r (project v f xs c) j g t := by
  cases h : book f xs c <;> simp [right,←book_iff,h,remedy]

theorem order_iff (v f xs r c j g e t) : award v f xs r c j g e t=some true ↔
    Full f xs c ∧ (∀ y∈prior c t,e.uid≠y.uid) ∧ Open r (project v f xs c) j g e t := by
  have k : EventKeys.disjoint [e] (prior c t)=true ↔ ∀ y∈prior c t,e.uid≠y.uid := by
    simp [EventKeys.disjoint_iff]
  rw [←k,←book_iff,←signature]
  cases h : book f xs c <;> cases a : EventKeys.disjoint [e] (prior c t) <;>
    simp [award,h,a]

theorem empty (b : Bond) (ys : List Pay) (t : Moment)
    (h : ∀ e∈ys,e.time.through t=true → ¬Qualifies b (creditedAs b e)) :
    volume b t ys=0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have k : ¬(y.time.through t=true ∧ b.direct y=true) := by
      rintro ⟨w,g⟩
      have a := (direct_iff ..).mp g
      exact h y (by simp) w ⟨a.1,a.2.1,⟨rfl,a.2.2.1.2⟩,a.2.2.2⟩
    rw [volume,if_neg k,ih (fun z m => h z (List.mem_cons_of_mem _ m)),Nat.zero_add]

theorem unperformed (v f xs r c j g t) (a : right v f xs r c j g t=some true) :
    total v f xs t=0 := by
  obtain ⟨b,p,_⟩ := (remedy_iff ..).mp a
  have h : ∀ e∈entries v f xs,e.time.through t=true →
      ¬Qualifies c.q.debt (creditedAs c.q.debt e) := p.2.2.2.2.2.2
  rw [←(paid v f xs t b.2.2.1).1,←b.1]
  exact empty _ _ _ h

theorem noSubstitution (v f xs r c j g e t) (u : 0<total v f xs j.start) :
    award v f xs r c j g e t≠some true := by
  intro w
  obtain ⟨b,_,p,_⟩ := (order_iff ..).mp w
  exact Nat.ne_of_gt u (unperformed v f xs r c j g j.start ((remedy_iff ..).mpr ⟨b,p⟩))
end Dogma.Redress.Replacement.Repair.Postings
