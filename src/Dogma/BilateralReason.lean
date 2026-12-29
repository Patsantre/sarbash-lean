import Dogma.BilateralEntry


set_option autoImplicit false
namespace Dogma.SingleConform.TwoSides.Reason
open Quality Standard

inductive Fault where
  | notDirect | amount | early | late | place (rule : Standard.Rule) | receipt
  deriving Repr, DecidableEq

def places (o : Order) (a : Run) :=
  ((program o.atPlace).filter fun r => r.n != a.event.place).map Fault.place

theorem rule_iff (o a r) : Fault.place r ∈ places o a ↔
    Governs o.atPlace r ∧ r.n≠a.event.place := by
  simp [places,List.mem_map,List.mem_filter,select_iff]

theorem wrongAddress (xs : List Standard.Rule) n :
    (∃ r, Governs xs r ∧ r.n≠n) ↔ xs≠[] ∧ ¬Site .jointly xs n := by
  constructor
  · rintro ⟨r,⟨u,g⟩,bad⟩
    refine ⟨fun e => by simp [e] at u,?_⟩
    rintro (⟨⟨a,f,p⟩,all⟩|⟨_,_,all⟩)
    · exact bad (all r u (g.resolve_right (fun h => h a f p)))
    · exact bad (all r u)
  · rintro ⟨kept,h⟩
    by_cases b : ∃ r ∈ xs, Primary r
    · apply Classical.byContradiction
      intro bad
      exact h (.inl ⟨b, fun r u p => Classical.byContradiction fun v =>
        bad ⟨r,⟨u,.inl p⟩,v⟩⟩)
    · apply Classical.byContradiction
      intro bad
      refine h (.inr ⟨b,kept,?_⟩)
      intro r u
      exact Classical.byContradiction fun v =>
        bad ⟨r,⟨u,.inr (fun a f p => b ⟨a,f,p⟩)⟩,v⟩

def issue (b : Bool) (v : Fault) := if b then [v] else []

def sold (o : Order) (s : Moment) (a : Run) :=
  let e := a.event.act
  if o.claim.direct e then
    issue (e.what.units != o.claim.units) .amount ++ issue (e.time.earlier s) .early ++
    issue (o.due.earlier e.time) .late ++ places o a
  else [.notDirect]

private theorem appended (f : Fault) (xs ys : List Fault) :
    f ∈ xs++ys ↔ f ∈ xs ∨ f ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,or_assoc]

theorem issue_iff (b x) : (∃ f, f ∈ issue b x) ↔ b=true := by cases b <;> simp [issue]
theorem faults (o s a) :
    (∃ f, f ∈ sold o s a) ↔ check .jointly o s a.event=.no := by
  rw [check_no]
  have p : (∃ f, f ∈ places o a) ↔ o.atPlace≠[] ∧ ¬Site .jointly o.atPlace a.event.place := by
    rw [←wrongAddress]
    constructor
    · rintro ⟨f,m⟩
      obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
      exact ⟨r,(rule_iff ..).mp (List.mem_map.mpr ⟨r,g,rfl⟩)⟩
    · rintro ⟨r,g⟩
      exact ⟨_,(rule_iff ..).mpr g⟩
  cases e : o.claim.direct a.event.act <;>
    simp [sold,e,Deviation,←direct_iff,appended,exists_or,issue_iff,p,or_assoc]

theorem source_iff (o s a r) :
    Fault.place r ∈ sold o s a ↔ Qualifies o.claim a.event.act ∧
      Governs o.atPlace r ∧ r.n≠a.event.place := by
  cases e : o.claim.direct a.event.act <;>
    simp [sold,e,←direct_iff,appended,rule_iff,issue]
  repeat' first | split | simp_all

structure Record where
  debtor : Person
  creditor : Person
  checks : Evidence × Evidence × Evidence
  deliveryFaults : List Fault
  noReceipt : Bool
  deriving Repr, DecidableEq

def record (o : Order) (s f : Moment) (a : Run) (z : Result) : Record :=
  ⟨o.claim.debtor,o.claim.creditor,(z.debtor,z.creditor,z.joint),sold o s a,
    confirm o.claim f a == .no⟩
def assess (o : Order) (s f : Moment) (w a : Run) :=
  (assessDelivery o s f w a).map (record o s f a)

theorem record_iff (o s f w a r) : assess o s f w a=some r ↔
    ∃ z, assessDelivery o s f w a=some z ∧ record o s f a z=r := by simp [assess]

theorem breach (o s f w a r) (h : assess o s f w a=some r) :
    r.checks.2.2=.no ↔ (∃ k, k ∈ r.deliveryFaults) ∨ r.noReceipt=true := by
  obtain ⟨z,ok,rfl⟩ := (record_iff ..).mp h
  unfold assessDelivery at ok
  split at ok
  · contradiction
  have j := ((result ..).mp ok).2.2.2.2.1
  change z.joint=.no ↔ (∃ k, k ∈ sold o s a) ∨ (confirm o.claim f a == .no)=true
  rw [j,bad_iff,faults,beq_iff_eq]
  cases d : o.claim.direct a.event.act <;>
    simp [delivery,terms,who,d,or_assoc]
  exact Or.inl ((check_no ..).mpr (.inl (fun p => by rw [(direct_iff ..).mpr p] at d; contradiction)))

theorem place_iff (o s f w a z) (h : assess o s f w a=some z) (r) :
    Fault.place r ∈ z.deliveryFaults ↔ Qualifies o.claim a.event.act ∧
      Governs o.atPlace r ∧ r.n≠a.event.place := by
  obtain ⟨_,_,rfl⟩ := (record_iff ..).mp h
  exact source_iff ..
theorem roles (o s f w a z) (h : assess o s f w a=some z) :
    z.debtor=o.claim.debtor ∧ z.creditor=o.claim.creditor := by
  obtain ⟨_,_,rfl⟩ := (record_iff ..).mp h
  exact ⟨rfl,rfl⟩

theorem pending (o s f w a r) (h : assess o s f w a=some r)
    (u : r.checks.2.2=.unknown) : (¬ ∃ k, k ∈ r.deliveryFaults) ∧ r.noReceipt=false := by
  have b := breach _ _ _ _ _ _ h
  rw [u] at b
  simpa using b
end Dogma.SingleConform.TwoSides.Reason
