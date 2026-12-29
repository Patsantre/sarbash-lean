import Dogma.OptionalFilingPart




set_option autoImplicit false
namespace Dogma.Optional.Filing
open Alternative Time Demand

structure Report where
  whole : Demand.Report
  expression : Voice
  portion : Option Instalments.Answer
  mustAccept : Verdict
  received : Bool
  balance : Account
  deriving Repr, DecidableEq

abbrev Report.linked (y : Report) := y.whole.linked
abbrev Report.replaced (y : Report) := y.whole.replaced



def Report.applied (y : Report) : Verdict := y.whole.canOffer.restrict y.received



def Report.principal (y : Report) : Option Reply :=
  if y.received && !y.whole.received then none else some y.whole.principal

def report (r : Rule) (f : File) : Report :=
  ⟨Demand.report r f.i,voice f,part f,due r f,received f,account f⟩

def evaluate (r : Rule) (f : File) : Option Report :=
  if status f = .ready then some (report r f) else none

structure Result where
  state : Status
  place : Slot
  parties : Bool
  permission : Option Verdict
  facts : Option Report
  deriving Repr, DecidableEq



def examine (r : Rule) (f : File) (s : Step) : Result :=
  ⟨status f,slot f s,forward f.i s,mayPropose r f s,evaluate r f⟩

theorem evaluate_iff (r f y) : evaluate r f = some y ↔ Valid f ∧ report r f = y := by
  by_cases v : status f = .ready <;> simp [evaluate,v,← status_iff]

theorem old_report (r f y) (a : evaluate r f = some y) :
    Demand.evaluate r f.i = some y.whole ∧
    decision r f.i.x f.i.z f.i.t f.i.h = some y.whole.principal := by
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp a
  have p := (Demand.evaluate_iff r f.i (Demand.report r f.i)).mpr ⟨v.1,rfl⟩
  exact ⟨p,old_reply _ _ _ p⟩



theorem public_duty (r f) :
    (∃ y, evaluate r f = some y ∧ y.mustAccept = .yes) ↔
      ∃ b, f.i.h.tender = some b ∧
        mayPropose r f b.start = some .yes ∧ Meets f b := by
  constructor
  · rintro ⟨y,g,d⟩
    obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp g
    change due r f = .yes at d
    cases k : f.i.h.tender with
    | none => simp [due,k,Verdict.restrict,Option.any] at d
    | some b =>
      obtain ⟨m,w⟩ := (due_iff _ _ _ k).mp d
      exact ⟨b,rfl,(locked _ _ _ k _ _).mpr
        ⟨v,rfl,(linked_iff _ _ _ k).mpr ⟨m.1.1,w⟩⟩,m⟩
  · rintro ⟨b,k,q,m⟩
    obtain ⟨v,_,_,w⟩ := (mayPropose_iff ..).mp q
    exact ⟨report r f,(evaluate_iff ..).mpr ⟨v,rfl⟩,(due_iff _ _ _ k).mpr ⟨m,w⟩⟩

theorem public_gap (r f) :
    (∃ y, evaluate r f = some y ∧ y.mustAccept = .yes ∧ y.whole.mustAccept = .no) ↔
      ∃ b, f.i.h.tender = some b ∧ Valid f ∧ Order f b ∧
        Instalments.Due f.parts (debt f) b.offer ∧ b.offer.what.units < f.i.z.backup.units ∧
        Window r f.i b.start := by
  constructor
  · rintro ⟨y,g,d,u⟩
    obtain ⟨b,k,_⟩ := (public_duty ..).mp ⟨y,g,d⟩
    obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp g
    obtain ⟨p,w⟩ := (gap_iff _ _ _ v k).mp ⟨d,u⟩
    obtain ⟨⟨o,t⟩,l⟩ := (part_iff _ _ k).mp p
    exact ⟨b,k,v,o,t,l,w⟩
  · rintro ⟨b,k,v,o,t,l,w⟩
    exact ⟨report r f,(evaluate_iff ..).mpr ⟨v,rfl⟩,(gap_iff _ _ _ v k).mpr
      ⟨(part_iff _ _ k).mpr ⟨⟨o,t⟩,l⟩,w⟩⟩

theorem no_tender (r f y) (a : evaluate r f = some y) (n : f.i.h.tender = none) :
    (y.expression = .backup ↔ ∃ e, f.statement = some e ∧
      e.what.responseTo = none ∧ Directed f.i e) ∧
    (y.whole.canOffer = .yes ↔ ∃ s, Recorded f.i s ∧
      Directed f.i s ∧ Window r f.i s) ∧
    y.portion = none ∧ y.mustAccept = .no ∧ y.linked = false ∧ y.received = false ∧
    y.applied = .no ∧ y.replaced = .no ∧ y.balance = settle f.i.z.backup.units 0 := by
  obtain ⟨b,_,l,_,e,_⟩ := Demand.no_tender _ _ _ (old_report _ _ _ a).1 n
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp a
  refine ⟨voice_iff f,b,?_,?_,l,?_,?_,e,?_⟩ <;>
    simp [report,part,due,received,account,Report.applied,n,Option.any,Verdict.restrict]

theorem applied_iff (r f b y) (k : f.i.h.tender = some b) (a : evaluate r f = some y) :
    y.applied = .yes ↔ Countable f b ∧ Taken f b ∧ Window r f.i b.start := by
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp a
  change (proposal r f.i).restrict (received f) = .yes ↔ _
  rw [restrict_yes,linked_iff _ _ _ k,received_iff _ _ k]
  exact ⟨fun ⟨⟨_,w⟩,c,t⟩ => ⟨c,t,w⟩,fun ⟨c,t,w⟩ => ⟨⟨c.1.1,w⟩,c,t⟩⟩

theorem replacement_iff (r f b y) (k : f.i.h.tender = some b) (a : evaluate r f = some y) :
    y.replaced = .yes ↔ y.mustAccept = .yes ∧ Taken f b ∧
      b.offer.what.units = f.i.z.backup.units := by
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp a
  change performance r f.i = .yes ↔ due r f = .yes ∧ _
  rw [performance_iff _ _ _ k,old_due _ _ _ v k,restrict_yes,beq_iff_eq]
  simp only [Taken,and_assoc,and_comm,and_left_comm]

theorem partial_receipt (r f b y) (k : f.i.h.tender = some b) (a : evaluate r f = some y)
    (p : b.offer.what.units < f.i.z.backup.units) (h : y.received = true) :
    y.linked = true ∧ y.replaced = .no ∧ y.principal = none ∧
    y.balance.credited = b.offer.what.units ∧
    y.balance.openAmount + b.offer.what.units = f.i.z.backup.units ∧
    0 < y.balance.openAmount := by
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp a
  change received f = true at h
  obtain ⟨c,l,_⟩ := remaining f b k h
  have d : delivered f.i = false := Bool.eq_false_iff.mpr
    (fun x => Nat.ne_of_lt p ((whole_received _ _ v k).mp x).2)
  refine ⟨(acknowledged_iff _ _ k).mpr ((received_iff _ _ k).mp h).2,?_,?_,c,l,?_⟩
  · change performance r f.i = .no
    simp [old_receipt r f b v k,Verdict.restrict,Nat.ne_of_lt p]
  · simp [Report.principal,report,Demand.report,h,d]
  · change 0 < (account f).openAmount
    omega

theorem no_repeat (r f y) (a : evaluate r f = some y) (h : y.received = true) (other : Rule) :
    (evaluate other f).bind Report.principal ≠ some .demand := by
  have m := (old_report _ _ _ a).1
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp a
  change received f = true at h
  rw [(evaluate_iff other f _).mpr ⟨v,rfl⟩]
  change (report other f).principal ≠ some .demand
  cases d : delivered f.i with
  | false => simp [Report.principal,report,Demand.report,h,d]
  | true =>
    have n := no_repeat_any _ _ _ m d other
    have j := (old_report other f _ ((evaluate_iff ..).mpr ⟨v,rfl⟩)).2
    intro eq
    apply n
    rw [j]
    simpa [Report.principal,report,Demand.report,d] using eq



theorem legacy (r f b y) (k : f.i.h.tender = some b) (a : evaluate r f = some y)
    (same : b.offer.what.units = f.i.z.backup.units ∨ y.portion ≠ some .mustAccept) :
    y.mustAccept = y.whole.mustAccept ∧
    (r = .deadline ∨ b.start.time.through f.i.a.deadline = true →
      obliged f.i.x f.i.z f.i.t b = some (decide (y.mustAccept = .yes)) ∧
      complete f.i.x f.i.z f.i.t b = some (decide (y.replaced = .yes))) := by
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp a
  have e : due r f = Demand.due r f.i := by
    rw [old_due _ _ _ v k]
    by_cases eq : b.offer.what.units = f.i.z.backup.units
    · simp [eq,Verdict.restrict]
    have nt := same.resolve_left eq
    have m : ¬ Meets f b := fun m => nt ((part_iff _ _ k).mpr
      ⟨m,Nat.lt_of_le_of_ne (quantity _ _ (countable _ _ m)).2.2 eq⟩)
    rw [(due_no r f b k).mpr (.inl m)]
    simp [Verdict.restrict]
  refine ⟨e,?_⟩
  change _ → obliged _ _ _ _ = some (decide (due r f = .yes)) ∧
    complete _ _ _ _ = some (decide (performance r f.i = .yes))
  rw [e]
  rintro (rfl|early)
  · exact Demand.legacy _ v.1 _ k
  · exact legacy_early _ _ v.1 _ k early





private def companion (h : History) (s : Step) :=
  if h.primary = some s then h.reserve
  else if h.reserve = some s then h.primary
  else h.primary.orElse (fun _ => h.reserve)

def withTender (f : File) (b : Tender) : File :=
  {f with i := {f.i with h := {f.i.h with
    primary := companion f.i.h b.start, reserve := none, tender := some b}}}



def attach (f : File) (b : Tender) : Option File :=
  if status f = .ready ∧ f.i.h.tender = none ∧ (slot f b.start).available then
    some (withTender f b)
  else none

theorem attach_iff (f b g) : attach f b = some g ↔
    Valid f ∧ f.i.h.tender = none ∧ Room f b.start ∧ withTender f b = g := by
  simp only [attach,← status_iff,← slot_iff,← and_assoc]
  split <;> simp_all

theorem preserves (f b g) (p : attach f b = some g) (s : Step) :
    g.i.h.tender = some b ∧ g.i.h.demand = f.i.h.demand ∧ g.i.h.suit = f.i.h.suit ∧
    g.statement = f.statement ∧ g.parts = f.parts ∧
    (Recorded g.i s ↔ Recorded f.i s ∨ b.start = s) := by
  obtain ⟨_,n,a,rfl⟩ := (attach_iff ..).mp p
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  simp only [Room,n] at a
  simp only [Recorded,withTender,startOf,n,Option.some.injEq]
  by_cases e : f.i.h.primary = some b.start
  · simp [companion,e,or_assoc,or_comm,or_left_comm]
  by_cases d : f.i.h.reserve = some b.start
  · simp [companion,e,d,or_assoc,or_comm,or_left_comm]
  rcases ((a.resolve_left e).resolve_left d).1 with z | z
  · simp [companion,Option.orElse,e,d,z,or_comm]
  · cases k : f.i.h.primary <;> simp [companion,Option.orElse,e,d,z,k,or_comm] <;> simp_all [or_comm]

theorem attach_choice (r f b g) (p : attach f b = some g) (v : Valid g) :
    mayPropose r g b.start = mayPropose r f b.start := by
  obtain ⟨u,_,a,rfl⟩ := (attach_iff ..).mp p
  have prior := (answer_iff r f b.start _).mpr ⟨u,a,rfl⟩
  rw [prior]
  apply (answer_iff ..).mpr
  exact ⟨v,by simp [Room,withTender],rfl⟩



theorem attach_duty (r f b g) (p : attach f b = some g) :
    (∃ y, evaluate r g = some y ∧ y.mustAccept = .yes) ↔
      Valid g ∧ mayPropose r f b.start = some .yes ∧ Meets f b := by
  have k := (preserves _ _ _ p b.start).1
  have m : Meets f b ↔ Meets g b := by
    rw [← ((attach_iff ..).mp p).2.2.2]
    rfl
  rw [public_duty,k]
  simp only [Option.some.injEq,exists_eq_left',m]
  constructor
  · rintro ⟨c,t⟩
    have v := ((mayPropose_iff ..).mp c).1
    exact ⟨v,(attach_choice r f b g p v).symm.trans c,t⟩
  · rintro ⟨v,c,t⟩
    exact ⟨(attach_choice r f b g p v).trans c,t⟩



theorem swap_result (r f s) (n : f.i.h.tender = none) :
    examine r (swap f) s = examine r f s := by
  have h : Demand.report r (swap f).i = Demand.report r f.i := by
    simp only [Demand.report,performance,Demand.due,proposal,reply,tie,Time.claim,
      (swap_facts f n 0).1]
    simp only [swap,Input.a,n,delivered,settled,acknowledged,principalBegun,startOf,commenced,
      usable,undecided,alreadyBlocked,
      principalReceipt,discrepancy,Option.any,Bool.or_comm]
  simp only [examine,swap_iff r f n,swap_status f n,swap_slot f n,evaluate,report,h]
  simp [swap,part,received,account,n,Option.any,due,Verdict.restrict]
  exact ⟨rfl,rfl⟩



structure Findings (r : Rule) (f : File) (b : Tender) (y : Report) : Prop where
  base : Demand.Findings r f.i b y.whole
  separate : Separate f
  expression : y.expression = voice f
  portion : (Order f b ∧ y.portion =
      some (Instalments.decidePart f.parts.threshold (schedule f) b.offer)) ∨
    (¬ Order f b ∧ y.portion = none)
  duty : Means y.mustAccept (Meets f b ∧ Window r f.i b.start)
    (Meets f b ∧ ¬ Obstacle r f.i b.start Before ∧ Obstacle r f.i b.start Eq)
  receipt : y.received = true ↔ Countable f b ∧ Taken f b
  balance : Balances f.i.z.backup.units (if y.received then b.offer.what.units else 0) y.balance

private theorem portion_iff (f b) (k : f.i.h.tender = some b) (x) :
    part f = x ↔ (Order f b ∧ x =
      some (Instalments.decidePart f.parts.threshold (schedule f) b.offer)) ∨
      (¬ Order f b ∧ x = none) := by
  cases t : order f b <;> simp [part,k,t,← order_iff] <;> exact eq_comm

theorem exact_report (r f b) (k : f.i.h.tender = some b) (y) :
    evaluate r f = some y ↔ Findings r f b y := by
  rw [evaluate_iff]
  have vol : account f = settle f.i.z.backup.units (if received f then b.offer.what.units else 0) := by
    simp [account,k]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨Demand.findings _ _ _ k v.1,v.2,rfl,(portion_iff _ _ k _).mp rfl,
      ⟨due_iff _ _ _ k,due_priority _ _ _ k⟩,received_iff _ _ k,
      (settle_iff ..).mp vol.symm⟩
  · intro u
    have e := (Demand.evaluate_iff ..).mp ((Demand.exact_report _ _ _ k _).mpr u.base)
    have d : due r f = y.mustAccept :=
      Means.unique ⟨due_iff _ _ _ k,due_priority _ _ _ k⟩ u.duty
    have a : received f = y.received :=
      Bool.eq_iff_iff.mpr ((received_iff _ _ k).trans u.receipt.symm)
    have p := (portion_iff _ _ k _).mpr u.portion
    have z := (settle_iff ..).mpr u.balance
    refine ⟨⟨e.1,u.separate⟩,?_⟩
    rw [report,vol,e.2,d,p,a,z,← u.expression]

end Dogma.Optional.Filing
