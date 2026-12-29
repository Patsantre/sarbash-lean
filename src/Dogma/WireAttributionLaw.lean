import Dogma.WireAttribution
set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire.Coherent
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee
open Liability (given codes)

theorem batch {v x o r} (h : r ∈ values v x o) :
    r ∈ Batch.answers (documents (sheet x o)) (exposureOf x o) (wires (sheet x o)) x.cut x.asOf :=
  (Batch.answers_iff ..).mpr ((permitted ..).mp h).2.2.2

theorem noRepeat {v x o r} (h : r ∈ values v x o) : Many.Distinct (codes (raw (sheet x o))) :=
  ((permitted ..).mp h).2.2.1.2.2.2.1

theorem evidence {x o r} (h : r ∈ values .joint x o) (u) (m : u ∈ side x.file x.cut) :
    (∃ n ∈ visible x.notes x.asOf u, Agent.Leg x.file x.authority [n] x.asOf u) ∧
    ∀ n ∈ visible x.notes x.asOf u, n.agency.allows (Recipient.arrives x.authority u.receipt)=true :=
  ((permitted ..).mp h).2.2.1.2.2.2.2 u m

theorem retained {v x src k r} (h : r ∈ values v x (.legal src k)) :
    x.file.proof.against=underlying x (.legal src k) ∧
    r.insurer.b.debtor=x.file.event.what.actor ∧ r.original.b.creditor=x.file.event.what.affected ∧
    r.insurer.b.creditor=x.file.contract.debtor ∧
    r.insurer.b.basis=.statute ∧ r.insurer.b.source=src ∧ r.insurer.b.key=k ∧
    r.original.b.basis=.statute ∧ r.original.b.source=src ∧ r.original.b.key=k ∧
    r.insurer.terms=x.file.assessment.terms ∧ r.original.terms=r.insurer.terms := by
  obtain ⟨_,p,_,_,z⟩ := (Batch.member ..).mp (batch h)
  obtain ⟨_,_,against,_⟩ := p.1.1.2.1
  rw [←z]
  exact ⟨against,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem amounts {v x o r} (h : r ∈ values v x o) :
    r.proved ≤ r.received ∧ r.received ≤ x.file.contract.units ∧
    r.supported.credited ≤ r.insurer.b.units ∧
    r.insurer.b.units + r.original.b.units = (underlying x o).units ∧
    r.insurer.b.units ≤ (underlying x o).units ∧ r.insurer.b.units ≤ r.received ∧
    r.insurer.b.units = (if r.covered && r.responsible then min (underlying x o).units r.received else 0) ∧
    r.supported.credited =
      (if r.covered && r.responsible then min (underlying x o).units r.proved else 0) := by
  obtain ⟨p,d,s,b,g,_⟩ := Batch.limits (batch h)
  refine ⟨p,d,g.symm ▸ s,by rw [g]; exact b,?_⟩
  have z := ((Batch.member ..).mp (batch h)).2.2.2.2
  rw [←z]
  cases r.covered <;> cases r.responsible <;>
    simp [assess,acquire,exposureOf,exposure,right,settle] <;> omega

theorem accounting {v x o r} (h : r ∈ values v x o) :
    r.received + given (Agent.denied x.authority (raw (sheet x o))) = given (raw (sheet x o)) ∧
    r.proved + given (Agent.denied x.authority (documented x.asOf (raw (sheet x o)))) =
      given (documented x.asOf (raw (sheet x o))) := by
  have z := ((Batch.member ..).mp (batch h)).2.2.2.2
  rw [←z]
  simp only [assess,wires,Agent.see,documents_feed,raw,sheet,Agent.sums,and_self]

theorem statutory {v x o r y} (h : r ∈ values v x o) (m : y ∈ seen (wires (sheet x o)) x.cut)
    (n : Nat) (pos : 0<n) (s : Share) :
    Qualifies x.file.contract y.receipt ∧ ¬Qualifies (underlying x o) y.receipt ∧
    (∀ c, (eventAt (exposureOf x o) y n).cause ≠ .agreement c) ∧
    (Liability.partAt (exposureOf x o) y n).atDate=y.receipt.time ∧
    (change (reduced (exposureOf x o) n) (eventAt (exposureOf x o) y n) x.asOf true=some s ↔
      y.known.through x.asOf=true ∧ s=Liability.partAt (exposureOf x o) y n) := by
  have law := Batch.statutory (exposureOf x o) y n
  have sep := Batch.noDouble ((Batch.member ..).mp (batch h)).2.1 m
  exact ⟨sep.1,sep.2,law.2.2.2.2,law.2.1,Batch.changeAt_iff (batch h) m n pos s⟩
end Dogma.Cession.Policy.ClaimByWire.Coherent
