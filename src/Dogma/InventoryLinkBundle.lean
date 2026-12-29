import Dogma.InventoryLink
set_option autoImplicit false
namespace Dogma.BareSecurity.Ordinary.InventoryLink
open Cession.Bundle

theorem carries (f i r v s n a) :
    follow f i r v s n=some a ↔ AttachedTo f i r n ∧ Sold f s ∧
      ((Default v (focus i n).term ∧ a=.together) ∨
       (¬ Default v (focus i n).term ∧ a=.excepted)) := by
  simp only [follow,Bool.and_eq_true,valid_iff,sold_iff,← take_iff]
  cases take v (focus i n).term <;> simp [valid_iff,sold_iff,and_assoc] <;>
    exact fun _ _ => eq_comm

theorem inList (f i r v n) (h : AttachedTo f i r n) :
    successor f i n ∈ attached v f.route (stock i n) ↔ Default v (focus i n).term := by
  rw [follows]
  constructor
  · rintro ⟨a,_,_,d,e⟩
    have k := congrArg Satellite.term e
    change a.term = (focus i n).term at k
    rwa [← k]
  intro d
  exact ⟨focus i n,List.mem_cons_self ..,h.2.2.2.2.2.1,d,rfl⟩



theorem wholeList (f i r v s n a) :
    follow f i r v s n=some a ↔ AttachedTo f i r n ∧ s.pact.quantity=f.primary.b.units ∧
      ∃ b ys, bundle f i v s n=some (b,ys) ∧ b.b=acquired f ∧
       ((successor f i n ∈ ys ∧ a=.together) ∨
        (successor f i n ∉ ys ∧ a=.excepted)) := by
  rw [carries]
  constructor
  · rintro ⟨l,⟨q,z,c,u,id⟩,k⟩
    obtain ⟨_,complete,_,_,_,_,_,_,_,d,g⟩ := show AttachedTo f i r n from l
    let ys := attached v f.route (stock i n)
    refine ⟨l,q,linkedRight z.acquired ys,ys,
      (checked_iff ..).mpr ⟨complete,g,(whole_iff ..).mpr ⟨z,c,u,d,rfl,rfl⟩⟩,id,?_⟩
    rwa [inList f i r v n l]
  rintro ⟨l,q,b,ys,e,_,k⟩
  obtain ⟨z,c,_,_,_,eq⟩ := (whole_iff ..).mp ((checked_iff ..).mp e).2.2
  change attached v f.route (stock i n)=ys at eq
  rw [← eq,inList f i r v n l] at k
  exact ⟨l,⟨q,z,c,whole f s z q c⟩,k⟩

theorem unnamed (f i v k) (p : f.primary.terms.security=none) :
    applyTo f i .inventory v (.security k)=some .isolated →
    Unique f i ∧ k=.yes ∧ i.special=.no := by
  intro ans
  obtain ⟨h,g,w⟩ := (isolated_iff ..).mp ans
  have id := h.2.2.2.1
  simp [Identified,p] at id
  exact ⟨id,g,w⟩

end Dogma.BareSecurity.Ordinary.InventoryLink

namespace Dogma.BareSecurity.Independent
open Guarantee
set_option maxHeartbeats 1400000

def gate (f : File) (i : Note) :=
  Intake.applicable i.edition.document (instrument i) i.edition.document.filing
    f.route.date && (instrument i).id != f.primary.b.key &&
    (f.primary.terms.security==none || f.primary.terms.security==some (instrument i).id)

theorem gate_iff (f i) : gate f i=true ↔ AtTransfer f i := by
  simp [gate,AtTransfer,Reference,and_assoc]



def paired (f : File) (i : Note) (s r a e t) :=
  if gate f i then Match.Title.Spec.verified f.book (deal f i s) r a e t else none

theorem paired_iff (f i s r a e t p w) :
    (∃ z, paired f i s r a e t=some (z,p,w)) ↔
     AtTransfer f i ∧ assess f i (.both s)=some .together ∧ Payment f i s r a e t p w := by
  cases g : gate f i with
  | false =>
    have no : ¬AtTransfer f i := fun k => by rw [(gate_iff ..).mpr k] at g; contradiction
    simp [paired,g,no]
  | true =>
    have ok := (gate_iff ..).mp g
    simp only [paired,g,if_true,and_iff_right ok]
    exact verified_iff f i s r a e t p w ok
end Dogma.BareSecurity.Independent
