import Dogma.PledgeRoll
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll



def titles (w : Book) := w.docs.map fun d => (d,portion d w.portions)
def status (b : Case) (w : Book) : Status :=
  match titleOf b with
  | none => if clause b .title=none then .unclear else .noTitle
  | some z =>
    match clause b .security with
    | none => .unclear
    | some false => .otherTerms
    | some true => if table b w z then .resolved else .impossible

structure Reply where
  claim : Option Result
  finding : Status
  collateral : List (Leaf × Interest)
  deriving Repr, DecidableEq

def inspect (b : Case) (w : Book) : Reply :=
  ⟨titleOf b,status b w,if status b w=.resolved then titles w else []⟩

def Entitled (b : Case) (z : Result) :=
  Papers.bound b.payment b.claim b.paid=true ∧
  Exceptions.retains b.reading b.payment.i .title b.clauses=some true ∧
  permitted b.payment ∧
  (Cession.change b.payment.primary (entry b.payment) b.cut true).map Comparison.effect=some z

theorem title_iff (b w z) : (inspect b w).claim=some z ↔ Entitled b z := cross ..

theorem resolved_iff (b w z) :
    (inspect b w).claim=some z ∧ (inspect b w).finding=.resolved ↔
    Entitled b z ∧ Linked b w z := by
  rw [←title_iff b w]
  by_cases q : titleOf b=some z
  · simp only [inspect,status,q,true_and]
    cases a : clause b .security with
    | none => simp [Linked,a]
    | some x =>
      cases x
      · simp [Linked,a]
      · rw [←table_iff];split <;> simp_all
  · simp [inspect,q]

theorem entry_iff {b w z} (k : (inspect b w).claim=some z)
    (d : Leaf) (v : Interest) :
    (d,v) ∈ (inspect b w).collateral ↔
      Linked b w z ∧ d ∈ w.docs ∧ Shares (owns d) w.portions v.old v.fresh := by
  have r : status b w=.resolved ↔ Linked b w z := by
    have h := resolved_iff b w z
    rw [and_iff_right k,and_iff_right ((title_iff ..).mp k)] at h
    exact h
  simp only [inspect,←r]
  split
  · rename_i a
    cases v
    simp [titles,portion,a,←count_iff]
    constructor
    · rintro ⟨_,m,rfl,g⟩
      rw [g]
      exact ⟨m,rfl,rfl⟩
    · rintro ⟨m,rfl,rfl⟩
      exact ⟨_,m,rfl,rfl⟩
  · rename_i a
    simp [a]



theorem extent {b w z d v} (ok : (inspect b w).claim=some z)
    (m : (d,v) ∈ (inspect b w).collateral) :
    d.scope.lien.secured=z.successor.key ∧
    v.old≤z.held ∧ v.fresh≤z.successor.units ∧
    v.old+v.fresh=d.scope.maximum ∧
    ∀ n, d.scope.assigned=some n → n=v.fresh := by
  obtain ⟨link,h,p⟩ := (entry_iff ok ..).mp m
  obtain ⟨_,_,_,slice,docs⟩ := link
  obtain ⟨_,key,_,_,_,_,_,_,a,u,j,limit,chosen⟩ := docs d h
  obtain ⟨s,t⟩ := (count_iff ..).mpr slice.2.2
  obtain ⟨la,lu⟩ := (count_iff ..).mpr j
  obtain ⟨oa,ou⟩ := (count_iff ..).mpr p
  have sub := included (owns d) w.portions
  unfold total at sub
  rw [oa,ou,s,t] at sub
  rw [←oa,←ou,la,lu]
  exact ⟨key,by omega,by omega,limit,chosen⟩

theorem original {b w z v} (ok : (inspect b w).claim=some z)
    (m : (w.anchor,v) ∈ (inspect b w).collateral) :
    v ∈ interests z w.anchor.scope := by
  rw [extent_iff]
  obtain ⟨p,q,h,r,l⟩ := extent ok m
  exact ⟨((entry_iff ok ..).mp m).1.2.1,p.symm,q,h,r,l⟩

theorem allCovered {b w z d v} (ok : (inspect b w).claim=some z)
    (m : (d,v) ∈ (inspect b w).collateral)
    (entire : d.scope.maximum=z.held+z.successor.units) :
    v.old=z.held ∧ v.fresh=z.successor.units := by
  obtain ⟨_,a,u,s,_⟩ := extent ok m
  omega

theorem sameDebt {b w z} (ok : (inspect b w).claim=some z) :
    z.successor.units=b.payment.paid.attributed ∧
    z.held+z.successor.units=b.payment.primary.b.units ∧
    z.successor.creditor=b.payment.i.surety ∧ z.date=b.payment.move.date := by
  obtain ⟨_,_,_,h⟩ := (Papers.convey_iff ..).mp ok
  have p := ((title_iff ..).mp ok).2.2.1
  have le : b.payment.paid.attributed≤b.payment.primary.b.units := p.2.2.2.2.2.2.2
  subst z
  simp [made,basis,Cession.count,Nat.min_eq_right le,Nat.sub_add_cancel le]

end Dogma.Personal.Transfer.Collateral.Roll
