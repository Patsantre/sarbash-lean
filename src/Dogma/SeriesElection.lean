import Dogma.PairSafety
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Repeat.Common.Origin
open Life Life.Ledger Revision Integrated

theorem fromOffer (i z) (ok : Integrated.Recorded i z) (strictOK : z.passes strict=true)
    (j q) (m : ProposalCheck.Offer.mk j .excess q ∈ i.base.offers) :
    z.answer.choice j=some q := by
  have v : ProposalCheck.Valid i.base.offers z.answer := by
    apply ok.choices.mp
    simp [Integrated.Report.passes,strict] at strictOK
    exact strictOK.1.2
  have sel : z.answer.evidence.select j .excess=some q := by
    rw [ok.registry.2]
    exact (ProposalCheck.unique_iff.mp v.1) _ m
  exact ProposalCheck.honored ok.primary (ProposalCheck.confirmed_of sel (v.2 _ m).1)

theorem traced (i z) (ok : Integrated.Recorded i z) (j q)
    (conf : confirmed z.answer.principal z.answer.evidence j=some q) :
    ProposalCheck.Offer.mk j .excess q ∈ i.base.offers := by
  apply ProposalCheck.origin
  rw [←ok.registry.2]
  unfold confirmed proposal at conf
  split at conf
  · contradiction
  · rename_i p sel
    repeat' first | contradiction | split at conf
    dsimp only at conf
    split at conf <;> try contradiction
    have eq : p=q := Option.some.inj (show some p=some q from conf)
    exact eq ▸ sel

def Paid (h : History) (q : Path) := ∃ m ∈ h.actual.payments, m.path=q

theorem payment_iff (i z s h) (ok : Integrated.Recorded i z) (src : Pair.From z s h) (q) :
    h.pick .paymentsOnly=some q ↔ Paid h q := by
  constructor
  · intro pick
    cases a : h.actual.payments with
    | nil => simp [History.pick,a,List.isEmpty] at pick
    | cons m ms =>
      have mem : m ∈ h.actual.payments := by rw [a];exact List.mem_cons_self ..
      have recd := (Pair.actual _ _ _ _ ok src _ mem).2.1
      have ch := bindingPayment _ .paymentsOnly _ recd mem
      exact ⟨m,mem,Option.some.inj (ch.symm.trans pick)⟩
  rintro ⟨m,mem,rfl⟩
  exact bindingPayment _ _ _ (Pair.actual _ _ _ _ ok src _ mem).2.1 mem

theorem admitted (i z s h) (ok : Integrated.Recorded i z) (valid : z.passes strict=true)
    (src : Pair.From z s h) (q : Path) (extra : q.pool=.excess) :
    h.pick .recorded=some q ↔ Paid h q ∨ ProposalCheck.Offer.mk s.source .excess q ∈ i.base.offers := by
  have k : h.pick .recorded=h.recorded := by cases a : h.recorded <;> simp [History.pick,a]
  rw [k]
  have a : h.recorded=z.answer.choice s.source := congrArg History.recorded src.2
  constructor
  · rw [a,Revision.Answer.choice]
    cases act : (z.answer.accounts s.source).chosen with
    | none => exact fun conf => Or.inr (traced _ _ ok _ _ conf)
    | some p =>
      intro same
      have eq : p=q := Option.some.inj (show some p=some q from same)
      subst p
      obtain ⟨m,mem,key,way⟩ := (ProposalCheck.locked_iff ok.primary).mp act
      refine Or.inl ⟨m,?_,way⟩
      rw [src.2]
      change m ∈ z.answer.receipts.filter (fun x => x.source==s.source && x.path.pool== .excess)
      exact List.mem_filter.mpr ⟨mem,by simp [key,way,extra]⟩
  rintro (⟨m,mem,rfl⟩ | offer)
  · exact (Pair.actual _ _ _ _ ok src _ mem).2.1
  exact a.trans (fromOffer _ _ ok valid _ _ offer)

theorem gap (i z s h) (ok : Integrated.Recorded i z) (valid : z.passes strict=true)
    (src : Pair.From z s h) (q : Path) (extra : q.pool=.excess) :
    (h.pick .recorded=some q ∧ h.pick .paymentsOnly≠some q) ↔
      ProposalCheck.Offer.mk s.source .excess q ∈ i.base.offers ∧ ¬Paid h q := by
  rw [admitted _ _ _ _ ok valid src q extra,Ne,payment_iff _ _ _ _ ok src q]
  constructor
  · exact fun a => ⟨a.1.resolve_left a.2,a.2⟩
  exact fun a => ⟨Or.inr a.1,a.2⟩
end Dogma.Repeat.Common.Origin
