import Dogma.InsideShare



set_option autoImplicit false
namespace Dogma.Plural.InsideShare.Panel
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty names)

def allYes (r : Request) (vs : List Voice) :=
  (vs ++ r.signatures.map legacy).filter Voice.yes

theorem all_iff (r vs v) : v ∈ allYes r vs ↔
    (v∈vs ∨ ∃ a∈r.signatures,legacy a=v) ∧ v.yes=true := by
  have join (xs ys : List Voice) : v∈xs++ys ↔ v∈xs ∨ v∈ys := by
    induction xs <;> simp_all [or_assoc]
  simp [allYes,List.mem_filter,join,List.mem_map]

def clash (r : Request) (vs : List Voice) :=
  let xs := allYes r vs
  xs.any fun v => v.text.deed.duty != duty r && live r xs v.text

def Consistent (r : Request) (vs : List Voice) :=
  ∀ f, Live r (allYes r vs) f → f.deed.duty=duty r

theorem clash_iff (r vs) :
    clash r vs=true ↔ ∃ f, Live r (allYes r vs) f ∧ f.deed.duty≠duty r := by
  simp only [clash,List.any_eq_true,Bool.and_eq_true,bne_iff_ne,live_iff]
  constructor
  · exact fun ⟨v,_,a,b⟩ => ⟨v.text,b,a⟩
  rintro ⟨f,b,a⟩
  obtain ⟨v,m,rfl⟩ := witness b
  exact ⟨v,m,a,b⟩

theorem consistent_iff (r vs) : clash r vs=false ↔ Consistent r vs := by
  rw [←Bool.not_eq_true,clash_iff]
  simp [Consistent]

def allocate (r : Request) (vs : List Voice) :=
  if clash r vs then none else conclude r vs

theorem decision (r vs e s) : allocate r vs=some (e,s) ↔ Consistent r vs ∧ Solution r vs e s := by
  rw [←consistent_iff,←conclude_iff]
  cases h : clash r vs <;> simp [allocate,h]

def read (r : Request) (vs : List Voice) (p k : Person) (n : Nat) :=
  ((inspect r vs p k n).1,allocate r vs)

theorem externalAccount (r t : Request) (vs ws p k n)
    (hx : r.x=t.x) (hp : r.payer=t.payer) (hk : r.holder=t.holder) :
    (read r vs p k n).1=(read t ws p k n).1 :=
  outside r t vs ws p k n hx hp hk

theorem stop (r vs f) (liveFile : Live r (allYes r vs) f)
    (other : f.deed.duty≠duty r) :
    allocate r vs=none := by
  simp [allocate,(clash_iff ..).mpr ⟨f,liveFile,other⟩]

theorem preserved (r vs) (ok : Consistent r vs) : allocate r vs=conclude r vs := by
  simp [allocate,(consistent_iff ..).mpr ok]
end Dogma.Plural.InsideShare.Panel
