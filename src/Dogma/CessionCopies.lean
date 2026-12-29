import Dogma.CessionMaterials



set_option autoImplicit false
namespace Dogma.Cession.Materials.Form
open Obligations.ClaimTransfer
open Obligations.IndependentGuarantee.Presentation (CopyForm)

structure Act where
  transfer : Move
  who : Person
  paper : Key
  medium : CopyForm
  atTime : Moment
  empowered : Bool

structure Clause where
  paper : Key
  medium : CopyForm
  permitted : Bool
  signed : List Act

def accepts (m : Move) (q : Clause) (p : Person) (a : Act) :=
  a.transfer==m && a.who==p && a.paper==q.paper && a.medium==q.medium &&
    a.atTime.through m.date && a.empowered
def assents (m : Move) (q : Clause) (p : Person) :=
  ∃ a ∈ q.signed, a.transfer=m ∧ a.who=p ∧ a.paper=q.paper ∧ a.medium=q.medium ∧
    a.atTime.through m.date=true ∧ a.empowered=true
def agreed (m : Move) (q : Clause) :=
  q.permitted && q.signed.any (accepts m q m.old) && q.signed.any (accepts m q m.next)
theorem both (m q) : agreed m q=true ↔
    q.permitted=true ∧ assents m q m.old ∧ assents m q m.next := by
  simp [agreed,accepts,assents,List.any_eq_true,and_assoc]

def extend (xs : List CopyForm) (k : CopyForm) :=
  if xs.isEmpty then [] else k::xs

def specify (m : Move) (q : Clause) (n : Need) : Need :=
  if n.material==.document q.paper && agreed m q then
    {n with acceptedForms:=extend n.acceptedForms q.medium} else n

theorem stays (m q i xs) :
    specify m q ⟨.information i,xs⟩=⟨.information i,xs⟩ := rfl

theorem onePaper (m q xs) :
    specify m q ⟨.document q.paper,xs⟩=
      ⟨.document q.paper,if agreed m q then extend xs q.medium else xs⟩ := by
  cases w : agreed m q <;> simp [specify,w]

def listAt (r : Right) (e : Move) (c : Bargain) (t : Moment) (allowed complete : Bool)
    (q : Clause) (ds : List Need) (xs : List Row) :=
  if complete && (change r ⟨e,.agreement c,some e.date⟩ t allowed).isSome then
    pending .textual e .transaction t (ds.map (specify e q)) xs
  else none

theorem list_iff (r e c t a full q ds xs ys) :
    listAt r e c t a full q ds xs=some ys ↔
    full=true ∧ (∃ z, Change r ⟨e,.agreement c,some e.date⟩ t a z) ∧
    pending .textual e .transaction t (ds.map (specify e q)) xs=some ys := by
  simp only [←change_iff]
  cases h : change r ⟨e,.agreement c,some e.date⟩ t a <;> cases full <;> simp [listAt,h]

theorem missing (r e c t a full q ds xs n) :
    (∃ ys, listAt r e c t a full q ds xs=some ys ∧ n ∈ ys) ↔
    full=true ∧ (∃ z, Change r ⟨e,.agreement c,some e.date⟩ t a z) ∧
    e.date.through t=true ∧ Many.Distinct ((ds.map (specify e q)).map (·.material)) ∧
    n ∈ ds.map (specify e q) ∧
    ∀ x ∈ xs, x.delivers e e.old n t=false := by
  have h := task_iff .textual e .transaction t (ds.map (specify e q)) xs n
  simp only [provider,Option.some.injEq,exists_eq_left'] at h
  simp only [list_iff,and_assoc]
  constructor
  · rintro ⟨ys,k,l,u,v⟩
    exact ⟨k,l,h.mp ⟨ys,u,v⟩⟩
  · rintro ⟨k,l,f⟩
    obtain ⟨ys,u,v⟩ := h.mpr f
    exact ⟨ys,k,l,u,v⟩
end Dogma.Cession.Materials.Form
