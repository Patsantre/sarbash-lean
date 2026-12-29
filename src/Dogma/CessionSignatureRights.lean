import Dogma.CessionSignaturePool
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
namespace Dogma.Cession.SecondDisposition.Signatures
open Holder.Document AuthorityThen

theorem oldAnswer (q : Case) (r)
    (ha : both q.a.doc q.view.known (all q)=both q.a.doc q.view.known q.a.sale.proofs)
    (hc : both q.c.doc q.view.known (all q)=both q.c.doc q.view.known q.c.sale.proofs) :
    read q r=Journal.read q r := by
  have eq : evaluate (join q) (Journal.asOf q r)=evaluate q (Journal.asOf q r) :=
    bySignatures q _ _ _ _ ha hc _
  have oa : Journal.ordered (join q) r=Journal.ordered q r := rfl
  have ot : Journal.asOf (join q) r=Journal.asOf q r := rfl
  unfold read Journal.read
  simp only [eq,oa,ot]

theorem titles (q r z ys) :
    ((read q r).rows.earlier.transfer=some (z,ys) ↔ Earlier (join q) z ys) ∧
    ((read q r).rows.later.transfer=some (z,ys) ↔ Second (join q) z ys) := by
  obtain ⟨_,_,_,_,a,b⟩ := Journal.preserve (join q) r
  unfold read
  rw [a,b]
  exact transfer_iff ..

theorem oneOwner {q r z ys} (h : (read q r).rows.later.transfer=some (z,ys)) :
    (read q r).rows.earlier.transfer=none := by
  obtain ⟨_,_,_,_,a,b⟩ := Journal.preserve (join q) r
  unfold read at *
  rw [a]
  rw [b] at h
  exact noDouble (join q) _ _ h

theorem grounds (q r w) :
    w ∈ (read q r).rows.later.claims ↔
    (Linked q ∧ First (join q) ∧ Attempt (packet q.c (all q)) q.view) ∧ w=previous q ∨
    Defect (packet q.c (all q)) q.view q.rolls ∧ w=direct q.c := by
  unfold read
  rw [(Journal.preserve (join q) r).2.1]
  exact (claims_iff (join q) r w).2

theorem amount (q r n) :
    (read q r).rows.later.priceBack=some n ↔
    Journal.SameFile q r ∧
    Refund q.c q.view (requests (join q)) r.mode (Journal.asOf q r).secondPrice n := by
  unfold read
  cases h : Journal.ordered (join q) r with
  | false =>
    have b : ¬Journal.SameFile q r := by
      intro w
      have t := (Journal.agreement (join q) r).mpr w
      rw [h] at t
      contradiction
    simp [Journal.read,h,b,Journal.hide,Journal.erase]
  | true =>
    have b : Journal.SameFile q r := (Journal.agreement (join q) r).mp h
    simp only [Journal.read,h,b,if_true,true_and]
    exact (price_iff (join q) (Journal.asOf q r) n).2




theorem suspended (q : Case) (r)
    (h : both q.a.doc q.view.known (all q)=.conflict ∨
         both q.a.doc q.view.known (all q)=.unknown) :
    (read q r).rows.earlier.transfer=none ∧ (read q r).rows.later.transfer=none ∧
    (read q r).rows.earlier.unperformed=none ∧
    (read q r).rows.later.claims=personal (packet q.c (all q)) q.view q.rolls := by
  have a : first (join q)=none := by
    have i : both (join q).a.doc (join q).view.known (join q).a.sale.proofs=.conflict ∨
             both (join q).a.doc (join q).view.known (join q).a.sale.proofs=.unknown := h
    rcases i with t|t <;> simp [first,acquire,attempted,t]
  have f : failed (join q).a (join q).view (join q).rolls=false := by
    have i : both (join q).a.doc (join q).view.known (join q).a.sale.proofs=.conflict ∨
             both (join q).a.doc (join q).view.known (join q).a.sale.proofs=.unknown := h
    rcases i with t|t <;> simp [failed,denied,omitted,attempted,t]
  have b : second (join q)=none := by simp [second,retained,f]
  have w : requests (join q) = personal (packet q.c (all q)) q.view q.rolls := by
    simp [requests,repeated,a]
    <;> rfl
  obtain ⟨_,c,d,_,e,g⟩ := Journal.preserve (join q) r
  unfold read
  rw [c,d,e,g]
  refine ⟨a,b,?_,w⟩
  change (if failed (join q).a (join q).view (join q).rolls then _ else none)=none
  simp [f]

end Dogma.Cession.SecondDisposition.Signatures
