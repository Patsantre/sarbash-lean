import Dogma.PaymentPurpose





set_option autoImplicit false

namespace Dogma.Optional.Demand
open Alternative Time

structure Input where
  x : Text
  z : Pair
  t : Moment
  h : History
  deriving Repr, DecidableEq

abbrev Input.a (i : Input) := i.x.terms



def ready (i : Input) :=
  scope i.x i.z == .applicable && compatible i.h &&
  i.a.fromTime.through i.t && !discrepancy i.a i.z i.t i.h

def Valid (i : Input) :=
  (classify i.x = .optional i.z ∧ i.z.backup.mode = .doAct) ∧
  Consistent i.h ∧ i.a.fromTime.through i.t = true ∧
  ¬ discrepancy i.a i.z i.t i.h = true

theorem ready_iff (i) : ready i = true ↔ Valid i := by
  simp [ready, Valid, scope_iff, compatible_iff, and_assoc]

theorem Valid.fitting {i} (v : Valid i) : fits i.a i.z = true :=
  (fits_iff ..).mpr ((optional_iff ..).mp v.1.1).2



inductive Verdict where
  | no | priority | yes
  deriving DecidableEq, Repr

def assess (yes pending : Bool) : Verdict :=
  if yes then .yes else if pending then .priority else .no

def Verdict.restrict (p : Verdict) (condition : Bool) : Verdict :=
  if condition then p else .no

theorem assess_yes (yes pending) : assess yes pending = .yes ↔ yes = true := by
  cases yes <;> cases pending <;> decide

theorem restrict_yes (p c) : Verdict.restrict p c = .yes ↔ p = .yes ∧ c = true := by
  cases c <;> simp [Verdict.restrict]

theorem restrict_priority (p c) :
    Verdict.restrict p c = .priority ↔ p = .priority ∧ c = true := by
  cases c <;> simp [Verdict.restrict]



def right (r : Rule) (i : Input) (s : Step) :=
  assess (usable r i.a i.z i.t i.h s) (undecided r i.a i.z i.t i.h s)

def Window (r : Rule) (i : Input) (s : Step) : Prop :=
  match r with
  | .deadline => s.time.through i.a.deadline = true
  | .firstDemand => ¬ Blocks i.a i.z i.t s i.h.demand ∧ ¬ Blocks i.a i.z i.t s i.h.suit
  | .litigation => ¬ Blocks i.a i.z i.t s i.h.suit
  | .literal | .observed => True

theorem begun_iff (r i s) :
    Begun r i.a i.z i.t i.h s ↔ At i.a i.z.backup i.t i.a.d i.a.k s ∧ Window r i s := by
  cases r <;> simp [Begun, Window]

theorem right_iff (r i s) :
    right r i s = .yes ↔ At i.a i.z.backup i.t i.a.d i.a.k s ∧ Window r i s := by
  rw [right, assess_yes, usable_iff, begun_iff]




def candidate (i : Input) (s : Step) :=
  match i.h.tender with
  | some b => s == b.start
  | none => i.h.primary == some s || i.h.reserve == some s ||
      (i.h.reserve.isNone && compatible {i.h with reserve := some s})

def Candidate (i : Input) (s : Step) : Prop :=
  match i.h.tender with
  | some b => s = b.start
  | none => i.h.primary = some s ∨ i.h.reserve = some s ∨
      (i.h.reserve = none ∧ Consistent {i.h with reserve := some s})

theorem candidate_iff (i s) : candidate i s = true ↔ Candidate i s := by
  have n : i.h.reserve.isNone = true ↔ i.h.reserve = none := by
    cases i.h.reserve <;> simp
  cases k : i.h.tender <;> simp [candidate,Candidate,k,compatible_iff,n,or_assoc]

def mayPropose (r : Rule) (i : Input) (s : Step) :=
  if ready i && candidate i s then some (right r i s) else none

theorem mayPropose_iff (r i s) :
    mayPropose r i s = some .yes ↔
      Valid i ∧ Candidate i s ∧ At i.a i.z.backup i.t i.a.d i.a.k s ∧ Window r i s := by
  unfold mayPropose
  split <;> rename_i h <;> simp only [Bool.and_eq_true,ready_iff,candidate_iff] at h
  · simp [h.1,h.2,right_iff]
  · exact iff_of_false (by simp) (fun k => h ⟨k.1,k.2.1⟩)

theorem parties (r i s) (p : mayPropose r i s = some .yes) :
    s.what.actor = i.a.d ∧ s.what.to = i.a.k ∧ s.what.actor ≠ i.a.k ∧
    i.z.authorized = i.a.d ∧ menu i.t i.x i.z.backup = some false := by
  obtain ⟨v,_,a,_⟩ := (mayPropose_iff ..).mp p
  have k := ((optional_iff ..).mp v.1.1).2
  have e := a.2.2.1
  exact ⟨e,a.2.2.2.1,e ▸ k.1.1,k.2.2.2.1,Menu.reserveNever _ _ v.1.1 _⟩



def proposal (r : Rule) (i : Input) :=
  match i.h.tender with
  | some b => right r i b.start
  | none => assess (commenced r i.a i.z i.t i.h)
      ((startOf i.h).any (undecided r i.a i.z i.t i.h) ||
        i.h.primary.any (undecided r i.a i.z i.t i.h))

theorem bare_iff (r) (i : Input) (n : i.h.tender = none) :
    proposal r i = .yes ↔ ∃ s, (startOf i.h = some s ∨ i.h.primary = some s) ∧
      At i.a i.z.backup i.t i.a.d i.a.k s ∧ Window r i s := by
  simp only [proposal,n,assess_yes,commenced_iff,begun_iff]

theorem proposal_link (r) (i : Input) (v : Valid i) (b) (k : i.h.tender = some b) (s y) :
    mayPropose r i s = some y ↔ s = b.start ∧ proposal r i = y := by
  by_cases j : s = b.start <;> simp [mayPropose,(ready_iff ..).mpr v,candidate,k,j,proposal]

theorem linked_iff (r) (i : Input) (b) (k : i.h.tender = some b) :
    proposal r i = .yes ↔ At i.a i.z.backup i.t i.a.d i.a.k b.start ∧ Window r i b.start := by
  simp [proposal,k,right_iff]

def due (r : Rule) (i : Input) :=
  (proposal r i).restrict (i.h.tender.any (correct i.a i.z i.t))

def acknowledged (i : Input) := i.h.tender.any (took i.a i.z i.t)
def delivered (i : Input) := settled .observed i.a i.z i.t i.h
def performance (r : Rule) (i : Input) := (due r i).restrict (acknowledged i)

theorem due_iff (r) (i : Input) (b) (k : i.h.tender = some b) :
    due r i = .yes ↔ Corresponds i.a i.z i.t b ∧ Window r i b.start := by
  rw [due,restrict_yes,linked_iff r i b k,k]
  simp only [Option.any,correct_iff]
  exact ⟨fun ⟨⟨_,w⟩,c⟩ => ⟨c,w⟩,fun ⟨c,w⟩ => ⟨⟨c.2.1,w⟩,c⟩⟩

theorem due_priority (r) (i : Input) (b) (k : i.h.tender = some b) :
    due r i = .priority ↔ right r i b.start = .priority ∧ Corresponds i.a i.z i.t b := by
  simp only [due,restrict_priority,proposal,k,Option.any,correct_iff]

theorem acknowledged_iff (i : Input) (b) (k : i.h.tender = some b) :
    acknowledged i = true ↔ Accepted i.a i.z i.t b := by
  simp only [acknowledged,k,Option.any,took_iff]

theorem performance_iff (r) (i : Input) (b) (k : i.h.tender = some b) :
    performance r i = .yes ↔ due r i = .yes ∧ Accepted i.a i.z i.t b := by
  rw [performance,restrict_yes,acknowledged_iff i b k]

theorem settlement (r i) :
    performance r i = .yes ↔ Settled r i.a i.z i.t i.h := by
  cases k : i.h.tender with
  | none => simp [performance,restrict_yes,acknowledged,k,Option.any,Settled]
  | some b =>
    rw [performance_iff _ _ b k,due_iff _ _ b k]
    have s := fromTender i.h b k
    constructor
    · rintro ⟨⟨c,w⟩,a⟩
      exact ⟨b,k,s,(begun_iff ..).mpr ⟨c.2.1,w⟩,c,a⟩
    · rintro ⟨d,m,_,g,c,a⟩
      have eq := Option.some.inj (m.symm.trans k)
      subst d
      exact ⟨⟨c,((begun_iff ..).mp g).2⟩,a⟩

theorem delivered_iff (i : Input) (b) (k : i.h.tender = some b) :
    delivered i = true ↔ Corresponds i.a i.z i.t b ∧ Accepted i.a i.z i.t b := by
  rw [delivered,settled_iff,← settlement,performance_iff _ _ b k,due_iff _ _ b k]
  simp [Window]

theorem performance_facts (r i) :
    performance r i = .yes ↔ proposal r i = .yes ∧ delivered i = true := by
  cases k : i.h.tender with
  | none => simp [performance,restrict_yes,acknowledged,delivered,settled,k,Option.any]
  | some b =>
    rw [performance_iff _ _ b k,delivered_iff _ b k,due,restrict_yes,k]
    simp [Option.any,correct_iff,and_assoc]



theorem independent (r) (i : Input) (b : Tender) (answer : Option Step) :
    let set := fun e => {i with h := {i.h with tender := some {b with acceptance := e}}}
    proposal r (set answer) = proposal r (set b.acceptance) ∧
    due r (set answer) = due r (set b.acceptance) := by
  cases r <;> exact ⟨rfl,rfl⟩

end Dogma.Optional.Demand
