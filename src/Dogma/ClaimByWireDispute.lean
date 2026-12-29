import Dogma.ClaimByWireMinimum




set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire.Dispute
open Insurance Insurance.Batch Insurance.Batch.Payee
def version (q : Input) (ns : List Finding) := {q with notes:=ns}
def possible (q : Input) (ns : List Finding) :=
  checkLinks q && ns.all (fun d => decide (d ∈ q.notes)) &&
    !(values (version q ns)).isEmpty
def conditional (q : Input) (ns : List Finding) :=
  if possible q ns then directFloor (version q ns) else none
def examine (q : Input) (ns : List Finding) := (read q,conditional q ns)
theorem intact (q ns) : (examine q ns).1=read q := rfl

theorem fits (q ns) : possible q ns=true ↔
    Attached q ∧ (∀ d ∈ ns, d ∈ q.notes) ∧ ∃ r, Entitled (version q ns) r := by
  have k (z : List Batch.Result) : (!z.isEmpty)=true ↔ ∃ r, r ∈ z := by
    cases z with
    | nil => simp [List.isEmpty]
    | cons a l =>
      exact ⟨fun _ => ⟨a,.head _⟩,fun _ => rfl⟩
  simp only [possible,Bool.and_eq_true,checkLinks_iff,List.all_eq_true,decide_eq_true_eq,
    and_assoc,k,values_iff]
theorem amount (q ns n) : conditional q ns=some n ↔
    Attached q ∧ (∀ d ∈ ns, d ∈ q.notes) ∧
      (∃ r, Entitled (version q ns) r) ∧
      ∃ d, Dogma.Received q.file.contract q.cut (receipts q) d ∧
      n=(if q.file.applicable=.yes ∧ q.file.proof.responsible=.yes then min (debt q).units d else 0) := by
  unfold conditional
  split <;> rename_i h
  · obtain ⟨a,b,r,k⟩ := (fits ..).mp h
    rw [directFloor_iff]
    exact ⟨fun p => ⟨a,b,⟨r,k⟩,p.2⟩,
      fun p => ⟨complete_possible ((values_iff ..).mpr k),p.2.2.2⟩⟩
  · exact ⟨(fun a => by cases a),fun p => False.elim (h ((fits ..).mpr ⟨p.1,p.2.1,p.2.2.1⟩))⟩
theorem survives {q ns n} (h : conditional q ns=some n)
    (f : Recipient.File) (ds : List Finding) (t : Moment) (k : q.asOf.through t=true) {r}
    (z : r ∈ values {q with authority:=f,notes:=ds,asOf:=t}) :
    n≤r.supported.credited ∧ r.supported.credited≤r.insurer.b.units := by
  unfold conditional at h
  split at h
  · exact everyResolution h f ds t k z
  · cases h
end Dogma.Cession.Policy.ClaimByWire.Dispute
