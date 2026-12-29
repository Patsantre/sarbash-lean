import Dogma.ChoiceEvidenceAudit





set_option autoImplicit false
namespace Dogma.RefundDoubt.NoticeLog
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases

def receipts (s : Packet) (e : Life.Event) :=
  s.mail.any fun m => m.got.any fun g =>
    g.time.through s.asOf && g.time.earlier (atEvent e)

def ReceivedFirst (s : Packet) (e : Life.Event) :=
  ∃ m ∈ s.mail, ∃ g, m.got = some g ∧ g.time.through s.asOf = true ∧
    g.time.earlier (atEvent e) = true

theorem receipts_iff (s e) : receipts s e = true ↔ ReceivedFirst s e := by
  have each (m : Message) :
      m.got.any (fun g => g.time.through s.asOf && g.time.earlier (atEvent e)) = true ↔
      ∃ g, m.got = some g ∧ g.time.through s.asOf = true ∧ g.time.earlier (atEvent e) = true := by
    cases h : m.got <;> simp [h,Option.any]
  simp only [receipts,List.any_eq_true,each,ReceivedFirst]

def rows (i : Request) (j : EventId) :=
  i.input.story.raw.events.filter (fun e => e.id == j)

def notice (i : Request) (e : Life.Event) :=
  (E.readAt (.throughRow e.day e.order) (i.base.awareness e.id)).getD ({} : Awareness)

def agrees (i : Request) (s : Packet) (e : Life.Event) :=
  (i.base.awareness e.id).all (fun x => E.visibleAt (.throughRow e.day e.order) x) &&
    (notice i e).notifiedBefore.all (fun r => r == receipts s e)

def sound (i : Request) (s : Packet) (j : EventId) :=
  match rows i j with
  | [e] => agrees i s e
  | _ => false

def keys (q : Question) := q.costs.map Pair.Cost.source

def admits (i : Request) (s : Packet) (q : Question) :=
  full s && simultaneous i s && (keys q).all (sound i s)

def Compatible (i : Request) (s : Packet) (e : Life.Event) :=
  (∀ x, i.base.awareness e.id = some x → E.visibleAt (.throughRow e.day e.order) x = true) ∧
  ∀ r, (notice i e).notifiedBefore = some r → (r = true ↔ ReceivedFirst s e)

def Record (i : Request) (s : Packet) (q : Question) :=
  s.sent.exhaustive = .yes ∧ s.delivered.exhaustive = .yes ∧ OneCut i s ∧
  ∀ j ∈ keys q, ∃ e, rows i j = [e] ∧ Compatible i s e

theorem agrees_iff (i s e) : agrees i s e = true ↔ Compatible i s e := by
  simp only [agrees,Bool.and_eq_true,Compatible,← receipts_iff]
  apply and_congr
  · cases i.base.awareness e.id <;> simp [Option.all]
  · cases (notice i e).notifiedBefore with
    | none => simp [Option.all]
    | some b => cases b <;> cases receipts s e <;> simp [Option.all]

theorem admits_iff (i s q) : admits i s q = true ↔ Record i s q := by
  have eq (j) : sound i s j = true ↔ ∃ e, rows i j = [e] ∧ Compatible i s e := by
    unfold sound
    cases rows i j with
    | nil => simp
    | cons e es => cases es <;> simp [agrees_iff]
  simp only [admits,Record,full,List.all_eq_true,eq,Bool.and_eq_true,beq_iff_eq,
    simultaneous_iff,and_assoc]



def complete (i : Request) (s : Packet) (q : Question) : Request :=
  let update (j : EventId) : Option (E.Dated Awareness) :=
    if (j ∈ keys q) then
      match rows i j with
      | [e] => some ⟨e.day,e.order,⟨some (receipts s e),(notice i e).knewOtherwise⟩⟩
      | _ => i.base.awareness j
    else i.base.awareness j
  {i with base:={i.base with awareness:=update}}

theorem preserved (i s q j) (h : j ∉ keys q) :
    (complete i s q).base.awareness j = i.base.awareness j ∧
    (complete i s q).base.story = i.base.story ∧
    (complete i s q).base.facts = i.base.facts ∧
    (complete i s q).base.offers = i.base.offers ∧
    (complete i s q).documents = i.documents ∧ (complete i s q).payouts = i.payouts := by
  simp [complete,h]

theorem found (i s q j) (h : Record i s q) (k : j ∈ keys q) :
    ∃ e, e ∈ i.input.story.raw.events ∧ e.id = j ∧ Compatible i s e ∧
      (notice (complete i s q) e).knewOtherwise = (notice i e).knewOtherwise ∧
      ((notice (complete i s q) e).notifiedBefore = some true ↔ ReceivedFirst s e) ∧
      ((notice (complete i s q) e).notifiedBefore = some false ↔ ¬ ReceivedFirst s e) := by
  obtain ⟨e,m,c⟩ := h.2.2.2 j k
  have a : e ∈ rows i j := by rw [m]; simp
  obtain ⟨b,u⟩ := List.mem_filter.mp a
  have key := (beq_iff_eq ..).mp u
  subst j
  have w : notice (complete i s q) e =
      ⟨some (receipts s e),(notice i e).knewOtherwise⟩ := by
    simp [notice,complete,m,k,E.readAt,E.visibleAt]
  refine ⟨e,b,rfl,c,?_⟩
  simp [w,← receipts_iff]

def check (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (g : Option Gap) (j : EventId) :=
  if admits i s q then IndependentFacts.check v (complete i s q) s q g j else none

theorem check_iff (v i s q g j a) :
    check v i s q g j = some a ↔
    Record i s q ∧ a.source = j ∧ Independent v (complete i s q) s q g a ∧
      ∀ k ∈ branches (complete i s q) q g, IndependentFacts.Complete v k s q := by
  unfold check
  split
  · rename_i h
    simp [(admits_iff ..).mp h,IndependentFacts.check_iff]
  · rename_i h
    simp [mt (admits_iff ..).mpr h]

end Dogma.RefundDoubt.NoticeLog
