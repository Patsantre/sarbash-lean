import Dogma.PriorRecipient
set_option autoImplicit false
namespace Dogma.Timing.Fixed.Other.Prior.Piece
open DefaultTime





def amount (q : Route) := q.raw.proposal.what.units
def due (q : Route) := (rest (adjusted q)).units
def smaller (q : Route) := 0 < amount q ∧ amount q < due q

instance (q : Route) : Decidable (smaller q) := by unfold smaller; infer_instance

def focus (q : Route) : Record :=
  {projected (prepare q) with
    claim:={q.raw.claim with units:=amount q}, history:=[]}
def span (q : Route) : Term := {q.term with claim:=(focus q).claim}

def gate (w : Recipient.Reading) (v : Foreign.Reading) (q : Route) (a : ReplyAct) :=
  allowed w q && valid v (prepare q) a && intact (projected (prepare q)) q.term &&
    within (focus q) (span q)

def Foundation (w v q a) :=
  PriorOK w q ∧ Suitable v (prepare q) a ∧
  intact (projected (prepare q)) q.term = true ∧ within (focus q) (span q) = true

theorem gate_iff (w v q a) : gate w v q a = true ↔ Foundation w v q a := by
  simp [gate,Foundation,allowed_iff,valid_iff,and_assoc]

def balance (q : Route) (r : Reply) :=
  if r = .received then due q - amount q else due q

def make (q : Route) (a : ReplyAct) (p : Foreign.Reason) : Result :=
  ⟨q.raw.proposal,p,a.answer==.received,
    creditorLate (atReply (focus q) (span q) a.answer),balance q a.answer⟩

def evaluate (w v q a) :=
  if smaller q then
    if gate w v q a then (Foreign.grounds v (prepare q).offer).map (make q a) else []
  else decideAt w v q a

def Applies (w v q a) (z : Result) :=
  Foundation w v q a ∧ Foreign.Cause v (prepare q).offer z.ground ∧
  z.actual=q.raw.proposal ∧ z.got=(a.answer==.received) ∧
  z.creditorLate=(a.answer==.refused) ∧ z.unpaidToCreditor=balance q a.answer

theorem legacy {q} (e : ¬smaller q) (w v a) :
    evaluate w v q a = decideAt w v q a := by simp [evaluate,e]

theorem noOld {q} (e : smaller q) (w v a) :
    ¬ ∃ z, z ∈ decideAt w v q a := by
  rintro ⟨z,h⟩
  obtain ⟨p,_⟩ := (Prior.exact ..).mp h
  have t := ((Bool.and_eq_true ..).mp ((allowed_iff ..).mpr p)).2
  have u : amount q = due q := by
    rw [due,rest_iff t,amount]
    exact (congrArg (fun y : Item Delivery => y.what.units) (payable h).1.symm).trans (payable h).2.1
  exact (Nat.ne_of_lt e.2) u

theorem exact {q} (e : smaller q) (w v a z) :
    z ∈ evaluate w v q a ↔ Applies w v q a z := by
  rw [evaluate,if_pos e]
  cases u : gate w v q a
  · simp [Applies,←gate_iff,u]
  have h := (gate_iff ..).mp u
  have l : creditorLate (atReply (focus q) (span q) a.answer) = (a.answer==Reply.refused) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,mora _ _ _ h.2.2.2]
  cases z with
  | mk x p b t n =>
    simp only [if_true,List.mem_map,Applies,make,Result.mk.injEq,Foreign.grounds_iff,
      h,l,true_and]
    constructor
    · rintro ⟨_,k,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨k,rfl,rfl,rfl,rfl⟩
    rintro ⟨k,rfl,rfl,rfl,rfl⟩
    exact ⟨p,k,rfl,rfl,rfl,rfl,rfl⟩

theorem complete (w v q a z) : z ∈ evaluate w v q a ↔
    (smaller q ∧ Applies w v q a z) ∨ Entitlement w v q a z := by
  by_cases h : smaller q
  · have o : ¬ Entitlement w v q a z := fun k => noOld h w v a ⟨z,(Prior.exact ..).mpr k⟩
    simp only [exact h,h,true_and,o,or_false]
  simp [h,legacy h,Prior.exact]

theorem available {q} (e : smaller q) (w v a) :
    (∃ z, z ∈ evaluate w v q a) ↔ Foundation w v q a := by
  constructor
  · rintro ⟨z,j⟩
    exact ((exact e ..).mp j).1
  intro h
  obtain ⟨p,u⟩ := h.2.1.2.2.2.1
  exact ⟨make q a p,by
    rw [evaluate,if_pos e,if_pos ((gate_iff ..).mpr h),List.mem_map]
    exact ⟨p,(Foreign.grounds_iff ..).mpr u,rfl⟩⟩

theorem mandatory {w v q a z} (e : smaller q) (h : z ∈ evaluate w v q a) :
    Agency.Other.duty (prepare q).person v (prepare q).offer = some true ∧
    (∃ p ∈ q.offer.partRules, Instalments.Matches
      (Agency.Other.mapped (prepare q).offer).frame.asDebtor p) := by
  have l := ((exact e ..).mp h).1.2.1
  refine ⟨(Agency.Other.required ..).mpr ⟨l.2.1,l.2.2.1,l.2.2.2.1⟩,?_⟩
  rcases l.2.2.1.2.2.2.2 with t|k
  · have j : amount q = due q := by
      have a : q.raw.proposal = q.offer.frame.proposal := l.1.1
      rw [amount,a]
      exact t
    exact False.elim ((Nat.ne_of_lt e.2) j)
  exact k.2

end Dogma.Timing.Fixed.Other.Prior.Piece
