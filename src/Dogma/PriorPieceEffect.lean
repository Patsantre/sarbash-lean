import Dogma.PriorPiece
set_option autoImplicit false
namespace Dogma.Timing.Fixed.Other.Prior.Piece
open DefaultTime

theorem late_iff {w v q a z} (e : smaller q) (h : z ∈ evaluate w v q a) :
    (z.creditorLate = true ↔ a.answer = .refused) ∧
    (z.creditorLate = true ↔ Mora (atReply (focus q) (span q) a.answer)) := by
  obtain ⟨d,_,_,_,l,_⟩ := (exact e ..).mp h
  rw [l,beq_iff_eq,←creditor_iff,mora _ _ _ d.2.2.2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem unchanged {w v q a z} (e : smaller q) (h : z ∈ evaluate w v q a) :
    z.actual = q.raw.proposal ∧
    due q = q.raw.claim.units - Agency.History.total q.raw.proposal.time (prior q) ∧
    (z.got = true ↔ z.unpaidToCreditor < due q) ∧
    (z.got = false ↔ z.unpaidToCreditor = due q) ∧
    z.unpaidToCreditor + (if z.got then amount q else 0) = due q ∧
    0 < z.unpaidToCreditor := by
  obtain ⟨d,_,x,f,_,n⟩ := (exact e ..).mp h
  have t := ((Bool.and_eq_true ..).mp ((allowed_iff ..).mpr d.1)).2
  have pos := e.1
  have b := e.2
  refine ⟨x,by rw [due,rest_iff t],?_⟩
  rw [n,f,balance]
  cases a.answer <;> simp <;> omega

theorem actualReceipt {w v q a z} (e : smaller q) (h : z ∈ evaluate w v q a)
    (k : z.got=true) (r : Recipient.Reading) :
    z.unpaidToCreditor + amount q = due q ∧
    Recipient.routed r (prepare q).person (prepare q).offer.frame.asDebtor [] q.raw.proposal.time =
      some (settle (due q) (amount q)) := by
  have j := (unchanged e h).2.2.2.2.1
  rw [if_pos k] at j
  refine ⟨j,?_⟩
  have l := ((exact e ..).mp h).1.2.1
  have proper := l.2.2.1
  have d := (Foreign.receipt_iff _ z.got).mpr ⟨proper.1,proper.2.1,k⟩
  have y := (Agency.Other.credited r (prepare q).person (prepare q).offer
    z.got q.raw.proposal.time l.2.1 d).2.2
  have eq : q.raw.proposal = (prepare q).offer.frame.proposal := l.1.1
  have m : (prepare q).offer.frame.proposal.time.through q.raw.proposal.time=true := by
    rw [eq]; simp [Moment.through]
  rw [if_pos m,←eq] at y
  exact y

theorem priorCredit {w v q a z} (e : smaller q) (h : z ∈ evaluate w v q a)
    {x} (m : x ∈ prior q) :
    Recipient.routed w (original q) x [] q.raw.proposal.time =
      some (settle q.raw.claim.units x.what.units) := by
  have d := ((exact e ..).mp h).1.1
  have p := ((Bool.and_eq_true ..).mp ((allowed_iff ..).mpr d)).2
  have u := (Agency.History.credited _ _ _ q.raw.proposal.time p).2 x m
  rw [if_pos ((prior_iff ..).mp m).2] at u
  exact u

end Dogma.Timing.Fixed.Other.Prior.Piece
