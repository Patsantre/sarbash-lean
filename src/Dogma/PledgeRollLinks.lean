import Dogma.PledgeRollCredit
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll

def withOwner (d : Leaf) (p : Person) : Leaf :=
  {d with scope:={d.scope with lien:={d.scope.lien with provider:=p}}}

theorem provider (b : Case) (z xs d) (p q : Person)
    (hp : p≠b.payment.i.surety ∧ p≠b.payment.primary.b.creditor)
    (hq : q≠b.payment.i.surety ∧ q≠b.payment.primary.b.creditor) :
    checkLeaf b z xs (withOwner d p)=checkLeaf b z xs (withOwner d q) ∧
    portion (withOwner d p) xs=portion (withOwner d q) xs := by
  have a : other b (withOwner d p).scope=true := (other_iff ..).mpr hp
  have c : other b (withOwner d q).scope=true := (other_iff ..).mpr hq
  constructor
  · unfold checkLeaf
    simp only [a,c]
    rfl
  · rfl



theorem replaceFirst (b : Case) (w : Book) (p q : Person)
    (hp : p≠b.payment.i.surety ∧ p≠b.payment.primary.b.creditor)
    (hq : q≠b.payment.i.surety ∧ q≠b.payment.primary.b.creditor) :
    let a := {w with anchor:=withOwner w.anchor p}
    let c := {w with anchor:=withOwner w.anchor q}
    (inspect b a).finding=(inspect b c).finding ∧
    (inspect b a).collateral.map Prod.snd=(inspect b c).collateral.map Prod.snd := by
  intro a c
  have tab (z) : table b a z=table b c z := by
    have x := (provider b z w.portions w.anchor p q hp hq).1
    simp only [a,c,table, Book.docs, List.all_cons,x]
    rfl
  have same : status b a=status b c := by
    unfold status
    cases titleOf b with
    | none => rfl
    | some z => simp only [tab]
  refine ⟨same,?_⟩
  simp only [inspect,same]
  split
  · simp only [titles,a,c,Book.docs,List.map_cons]
    rfl
  · rfl

theorem together {b w z} (ok : (inspect b w).claim=some z)
    (live : (inspect b w).finding=.resolved) :
    ∀ d ∈ w.docs, ∃ v, (d,v) ∈ (inspect b w).collateral ∧
      v.fresh≤b.payment.paid.attributed ∧
      (d.scope.maximum=b.payment.primary.b.units → v.fresh=b.payment.paid.attributed) := by
  intro d hd
  have link := ((resolved_iff ..).mp ⟨ok,live⟩).2
  have m : (d,portion d w.portions) ∈ (inspect b w).collateral :=
    (entry_iff ok ..).mpr ⟨link,hd,(count_iff ..).mp ⟨rfl,rfl⟩⟩
  obtain ⟨s,n,_⟩ := sameDebt ok
  refine ⟨_,m,?_,?_⟩
  · rw [←s]; exact (extent ok m).2.2.1
  · intro cap; exact (allCovered ok m (cap.trans n.symm)).2.trans s

theorem noMix {b w z d e v u} (ok : (inspect b w).claim=some z)
    (g : (d,v) ∈ (inspect b w).collateral)
    (h : (e,u) ∈ (inspect b w).collateral)
    (same : ∀ x ∈ w.portions, x.id ∈ d.pieces ↔ x.id ∈ e.pieces) : v=u := by
  have eq := identical w.portions same
  unfold portion at eq
  have p := (count_iff ..).mpr ((entry_iff ok ..).mp g).2.2
  have q := (count_iff ..).mpr ((entry_iff ok ..).mp h).2.2
  rw [eq] at p
  cases u; cases v
  simp only [Interest.mk.injEq]
  exact ⟨p.1.symm.trans q.1,p.2.symm.trans q.2⟩

end Dogma.Personal.Transfer.Collateral.Roll
