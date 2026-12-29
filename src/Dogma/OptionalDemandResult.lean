import Dogma.OptionalDemandBoundary
import Dogma.PerformanceCompletion




set_option autoImplicit false
namespace Dogma.Optional.Demand
open Alternative Time

structure Report where
  canOffer : Verdict
  mustAccept : Verdict
  linked : Bool
  received : Bool
  replaced : Verdict
  inTime : Bool
  principal : Reply
  deriving Repr, DecidableEq


def report (r : Rule) (i : Input) : Report :=
  ⟨proposal r i, due r i, acknowledged i, delivered i, performance r i,
    i.h.tender.any (fun b => b.offer.time.inside i.a.fromTime i.a.deadline &&
      b.start.time.through b.offer.time && b.offer.time.through i.t), reply r i.a i.z i.t i.h⟩

def evaluate (r : Rule) (i : Input) :=
  if ready i then some (report r i) else none

theorem evaluate_iff (r i y) :
    evaluate r i = some y ↔ Valid i ∧ report r i = y := by
  by_cases h : ready i = true <;> simp [evaluate,h,←ready_iff]

theorem old_reply (r i y) (p : evaluate r i = some y) :
    decision r i.x i.z i.t i.h = some y.principal := by
  obtain ⟨v,rfl⟩ := (evaluate_iff ..).mp p
  exact (decision_iff ..).mpr ⟨v.1.1,v.1.2,rfl⟩

theorem eligible (r i) : (evaluate r i).isSome = true ↔ Valid i := by
  by_cases h : ready i = true <;> simp [evaluate,h,←ready_iff]



theorem domain_iff (r i) :
    Valid i ↔ ∃ q, decision r i.x i.z i.t i.h = some q ∧ q ≠ .inconsistent ∧ q ≠ .outside := by
  rw [← ready_iff]
  by_cases s : scope i.x i.z = .applicable
  · have f := (fits_iff ..).mpr ((optional_iff ..).mp ((scope_iff ..).mp s).1).2
    have eq : decision r i.x i.z i.t i.h = some (reply r i.a i.z i.t i.h) := if_pos s
    change fits i.a i.z = true at f
    simp only [eq,Option.some.injEq,exists_eq_left',ready,s,beq_self_eq_true,reply,f]
    cases compatible i.h <;> cases i.a.fromTime.through i.t <;>
      cases discrepancy i.a i.z i.t i.h <;> simp
    repeat' first | split | simp_all
  · simp [ready,decision,s]

theorem started (r i) (p : performance r i = .yes) :
    commenced r i.a i.z i.t i.h = true := by
  obtain ⟨b,_,s,g,_⟩ := (settlement ..).mp p
  exact (commenced_iff ..).mpr ⟨b.start,.inl s,g⟩

theorem done_iff (r) (i : Input) (v : Valid i) :
    reply r i.a i.z i.t i.h = .replacementDone ↔ performance r i = .yes := by
  have e := (settled_iff r i.a i.z i.t i.h).trans (settlement r i).symm
  by_cases p : performance r i = .yes
  · simp [reply,(compatible_iff ..).mpr v.2.1,v.fitting,v.2.2.1,v.2.2.2,
          tie,started r i p,e.mpr p,p]
  · have n := mt e.mp p
    simp [reply,(compatible_iff ..).mpr v.2.1,v.fitting,v.2.2.1,v.2.2.2,n,p]
    repeat' first | split | simp_all



theorem exercise_iff (r) (i : Input) (b) (k : i.h.tender = some b) :
    decision r i.x i.z i.t i.h = some .replacementDone ↔
      mayPropose r i b.start = some .yes ∧ Corresponds i.a i.z i.t b ∧ Accepted i.a i.z i.t b := by
  constructor
  · intro p
    have v := (domain_iff r i).mpr ⟨_,p,by decide,by decide⟩
    have d := (done_iff r i v).mp ((decision_iff ..).mp p).2.2
    obtain ⟨u,a⟩ := (performance_facts r i).mp d
    exact ⟨(proposal_link r i v b k _ _).mpr ⟨rfl,u⟩,(delivered_iff i b k).mp a⟩
  · rintro ⟨p,c,a⟩
    have v := ((mayPropose_iff ..).mp p).1
    have u := ((proposal_link r i v b k _ _).mp p).2
    exact (decision_iff ..).mpr ⟨v.1.1,v.1.2,(done_iff r i v).mpr
      ((performance_facts ..).mpr ⟨u,(delivered_iff i b k).mpr ⟨c,a⟩⟩)⟩

theorem late_iff (r) (i : Input) (v : Valid i) :
    reply r i.a i.z i.t i.h = .lateAcceptance ↔
      tie r i.a i.z i.t i.h = false ∧ performance r i ≠ .yes ∧ delivered i = true := by
  rw [Ne,settlement,←settled_iff]
  simp only [reply,(compatible_iff ..).mpr v.2.1,v.fitting,v.2.2.1,v.2.2.2,delivered]
  repeat' first | split | simp_all

theorem priority_iff (r) (i : Input) (v : Valid i) :
    reply r i.a i.z i.t i.h = .priorityOpen ↔ tie r i.a i.z i.t i.h = true := by
  simp [reply,(compatible_iff ..).mpr v.2.1,v.fitting,v.2.2.1,v.2.2.2]
  repeat' first | split | simp_all

theorem refusal_iff (r i s) :
    right r i s = .no ↔ usable r i.a i.z i.t i.h s = false ∧
      undecided r i.a i.z i.t i.h s = false := by
  unfold right
  cases usable r i.a i.z i.t i.h s <;> cases undecided r i.a i.z i.t i.h s <;> decide

def Recorded (i : Input) (s : Step) := startOf i.h = some s ∨ i.h.primary = some s

theorem closed_iff (r i) :
    (∀ s, Recorded i s → right r i s = .no) ↔
      commenced r i.a i.z i.t i.h = false ∧
      ((startOf i.h).any (undecided r i.a i.z i.t i.h) ||
       i.h.primary.any (undecided r i.a i.z i.t i.h)) = false := by
  unfold Recorded commenced
  cases startOf i.h <;> cases i.h.primary <;>
    simp [or_imp,forall_and,refusal_iff,Option.any,and_left_comm,and_assoc,and_comm]



def Retained (r : Rule) (i : Input) :=
  i.a.deadline.earlier i.t = true ∧ ¬ PrincipalStart i.a i.z i.h ∧
  ¬ ReceivedMain i.a i.z i.t i.h ∧ ¬ Settled .observed i.a i.z i.t i.h ∧
  (r ≠ .literal → ∀ s, Recorded i s → right r i s = .no)

theorem retained_iff (r) (i : Input) (v : Valid i) :
    reply r i.a i.z i.t i.h = .demand ↔ Retained r i := by
  have ok := (compatible_iff ..).mpr v.2.1
  rw [reply_iff,←fits_iff,←settled_iff,←settled_iff,←Time.claim_iff,Retained,
      ←starts_iff,←principal_iff,←settled_iff,closed_iff]
  by_cases actual : settled .observed i.a i.z i.t i.h = true
  · simp [actual]
  have no : ¬ settled r i.a i.z i.t i.h = true := by
    intro p
    have k := (settlement r i).mpr ((settled_iff ..).mp p)
    exact actual ((performance_facts ..).mp k).2
  by_cases lit : r = .literal
  · subst r
    have never : tie .literal i.a i.z i.t i.h = false := by
      unfold tie
      cases startOf i.h <;> cases i.h.primary <;> simp [undecided,Option.any]
    simp [Time.claim,never,ok,v.fitting,v.2.2.1,v.2.2.2,no,actual,and_assoc]
  · cases st : principalBegun i.a i.z i.h <;>
      cases bk : commenced r i.a i.z i.t i.h <;>
      simp [Time.claim,tie,ok,v.fitting,v.2.2.1,v.2.2.2,no,actual,lit,st,bk,and_assoc,and_left_comm,and_comm]



theorem literal_observed (i : Input) (v : Valid i) :
    reply .observed i.a i.z i.t i.h = .demand ↔
      reply .literal i.a i.z i.t i.h = .demand ∧
      commenced .observed i.a i.z i.t i.h = false := by
  rw [retained_iff _ _ v,retained_iff _ _ v,Retained,Retained,closed_iff]
  have never : ((startOf i.h).any (undecided .observed i.a i.z i.t i.h) ||
      i.h.primary.any (undecided .observed i.a i.z i.t i.h)) = false := by
    cases startOf i.h <;> cases i.h.primary <;> simp [undecided,Option.any]
  simp [never,and_assoc]



theorem no_repeat_any (r i y) (p : evaluate r i = some y) (a : y.received = true)
    (other : Rule) : decision other i.x i.z i.t i.h ≠ some .demand := by
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp p
  intro d
  exact no_repeat other _ _ _ _ ((settled_iff ..).mp a) ((decision_iff ..).mp d).2.2





def Report.effect (y : Report) (v : Dogma.Accepted.View) : Dogma.Accepted.State :=
  match y.principal with
  | .replacementDone => if v = .quotation ∧ y.inTime ≠ true then .noConclusion else .ended
  | .demand => .remains
  | _ => .noConclusion

theorem effect_iff (y : Report) (v) :
    y.effect v = .ended ↔ y.principal = .replacementDone ∧ (v = .quotation → y.inTime = true) := by
  unfold Report.effect
  cases y.principal <;> simp

theorem preserved_iff (r i y) (p : evaluate r i = some y) (v) :
    y.effect v = .remains ↔ Retained r i := by
  have test (o : Report) : o.effect v = .remains ↔ o.principal = .demand := by
    unfold Report.effect
    cases o.principal <;> simp <;> split <;> simp
  rw [test]
  obtain ⟨g,rfl⟩ := (evaluate_iff ..).mp p
  exact retained_iff r i g

theorem end_iff (r i y) (p : evaluate r i = some y) (v) (b) (k : i.h.tender = some b) :
    y.effect v = .ended ↔
      Corresponds i.a i.z i.t b ∧ Window r i b.start ∧ Accepted i.a i.z i.t b ∧
      (v = .quotation → b.offer.time.through i.a.deadline = true) := by
  obtain ⟨g,rfl⟩ := (evaluate_iff ..).mp p
  rw [effect_iff]
  simp only [report,done_iff r i g,performance_iff _ _ b k,due_iff _ _ b k,k,
    Option.any,Moment.inside,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨c,w⟩,a⟩,d⟩
    exact ⟨c,w,a,fun e => (d e).1.1.2⟩
  · rintro ⟨c,w,a,d⟩
    have l := c.2.1.2.2.2.2.2.1
    have m := c.2.2.2.1
    have n := c.2.2.2.2.1
    have birth : i.a.fromTime.through b.offer.time = true := by
      simp only [Moment.through_iff] at l m ⊢
      omega
    exact ⟨⟨⟨c,w⟩,a⟩,fun e => ⟨⟨⟨birth,d e⟩,m⟩,n⟩⟩

theorem never_both (r i y) (p : evaluate r i = some y) (v)
    (endHere : y.effect v = .ended) (other) : ¬ Retained other i := by
  have e := (effect_iff ..).mp endHere
  have g := (evaluate_iff ..).mp p
  rw [← retained_iff other i g.1]
  obtain ⟨h,rfl⟩ := g
  have d := (done_iff r i h).mp e.1
  intro a
  exact no_repeat_any _ _ _ p ((performance_facts ..).mp d).2 other
    ((decision_iff ..).mpr ⟨h.1.1,h.1.2,a⟩)




def receiptFile (i : Input) (b : Tender) (e : Step)
    (rules : List Standard.Rule) (place : Nat) : Dogma.Accepted.File :=
  ⟨⟨owes i.a i.z.backup, i.a.deadline, rules⟩,⟨b.offer,place,took i.a i.z i.t b⟩,!b.sound,
   ⟨e.uid,e.deal,e.time,⟨e.what.actor,e.what.debt,e.what.responseTo.getD e.uid,
       if b.acceptance == some e && took i.a i.z i.t b then .yes else .no⟩⟩,[],false⟩

private theorem confirmed_end (r i y) (p : evaluate r i = some y) (v) (b) (k : i.h.tender = some b)
    (e : Step) (a : b.acceptance = some e) (later : b.offer.time.earlier e.time = true)
    (rules place) (located : Standard.Allowed .alternative rules place)
    (done : y.replaced = .yes) :
    y.effect v = .ended ↔ Dogma.Accepted.State.ended ∈
      Dogma.Accepted.Completion.read (.decision v) (receiptFile i b e rules place) i.t := by
  have old := end_iff _ _ _ p v b k
  obtain ⟨_,rfl⟩ := (evaluate_iff ..).mp p
  obtain ⟨d,acc⟩ := (performance_iff r i b k).mp done
  obtain ⟨c,w⟩ := (due_iff r i b k).mp d
  rw [old,Dogma.Accepted.Completion.confirmed]
  obtain ⟨_,_,_,_,_,good,direct,size⟩ := c
  obtain ⟨q,l,addr,key,_,ne,_⟩ := acc
  have eq := Option.some.inj (l.symm.trans a)
  subst q
  obtain ⟨deal,debt,who,_,_,_,cut⟩ := addr
  have ack : Accepted i.a i.z i.t b :=
    ((performance_iff r i b k).mp done).2
  have corr := ((due_iff r i b k).mp d).1
  have recd := (took_iff ..).mpr ack
  unfold owes at direct
  cases v <;> simp [Dogma.Accepted.Frame,Dogma.Accepted.Proper,Quality.Exact,
      receiptFile,Moment.through_iff,located,good,direct,size,deal,debt,who,key,ne,
      later,cut,ack,corr,w,Evidence.allows,Trace.Admissible.nil,owes,recd,a]



theorem accepted_bridge (r i y) (p : evaluate r i = some y) (v) (b) (k : i.h.tender = some b)
    (c : Corresponds i.a i.z i.t b)
    (e : Step) (a : b.acceptance = some e) (later : b.offer.time.earlier e.time = true)
    (rules place) (located : Standard.Allowed .alternative rules place) :
    y.effect v = .ended ↔ Window r i b.start ∧ Dogma.Accepted.State.ended ∈
      Dogma.Accepted.Completion.read (.decision v) (receiptFile i b e rules place) i.t := by
  by_cases w : Window r i b.start
  · rw [and_iff_right w]
    by_cases t : Accepted i.a i.z i.t b
    · have e1 : y.replaced = .yes := by
        rw [← ((evaluate_iff ..).mp p).2]
        exact (performance_iff _ _ b k).mpr ⟨(due_iff _ _ b k).mpr ⟨c,w⟩,t⟩
      exact confirmed_end r i y p v b k e a later rules place located e1
    · have bad : took i.a i.z i.t b = false := Bool.eq_false_iff.mpr (mt (took_iff ..).mp t)
      rw [end_iff _ _ _ p _ b k,Dogma.Accepted.Completion.confirmed]
      simp [t,Dogma.Accepted.Frame,receiptFile,bad]
  · rw [end_iff _ _ _ p _ b k]
    simp [w]



def Means (q : Verdict) (yes wait : Prop) :=
  (q = .yes ↔ yes) ∧ (q = .priority ↔ wait)

structure Findings (r : Rule) (i : Input) (b : Tender) (y : Report) : Prop where
  valid : Valid i
  offer : Means y.canOffer
    (At i.a i.z.backup i.t i.a.d i.a.k b.start ∧ Window r i b.start)
    (At i.a i.z.backup i.t i.a.d i.a.k b.start ∧
      ¬ Obstacle r i b.start Before ∧ Obstacle r i b.start Eq)
  duty : Means y.mustAccept
    (Corresponds i.a i.z i.t b ∧ Window r i b.start)
    (y.canOffer = .priority ∧ Corresponds i.a i.z i.t b)
  answer : y.linked = true ↔ Accepted i.a i.z i.t b
  fact : y.received = true ↔ Corresponds i.a i.z i.t b ∧ Accepted i.a i.z i.t b
  completion : Means y.replaced
    (y.mustAccept = .yes ∧ Accepted i.a i.z i.t b)
    (y.mustAccept = .priority ∧ Accepted i.a i.z i.t b)
  time : y.inTime = true ↔ i.a.fromTime.through b.offer.time = true ∧
    b.offer.time.through i.a.deadline = true ∧ b.start.time.through b.offer.time = true ∧
    b.offer.time.through i.t = true
  main : decision r i.x i.z i.t i.h = some y.principal

theorem findings (r) (i : Input) (b) (k : i.h.tender = some b) (v : Valid i) :
    Findings r i b (report r i) := by
  refine ⟨v,⟨linked_iff _ _ b k,?_⟩,⟨due_iff _ _ b k,?_⟩,
    acknowledged_iff i b k,delivered_iff i b k,⟨performance_iff _ _ b k,?_⟩,
    ?_,(decision_iff ..).mpr ⟨v.1.1,v.1.2,rfl⟩⟩
  · simp only [report,proposal,k,right_priority]
  · simp only [report,due_priority r i b k,proposal,k]
  · simp only [report,performance,restrict_priority,acknowledged_iff i b k]
  · simp [report,k,Option.any,Moment.inside,and_assoc]

theorem Means.unique {u v : Verdict} {p q : Prop} (f : Means u p q) (g : Means v p q) :
    u = v := by
  have h := f.1.trans g.1.symm
  have j := f.2.trans g.2.symm
  cases u <;> cases v <;> simp_all

theorem exact_report (r) (i : Input) (b) (k : i.h.tender = some b) (y) :
    evaluate r i = some y ↔ Findings r i b y := by
  rw [evaluate_iff]
  constructor
  · rintro ⟨v,rfl⟩
    exact findings r i b k v
  intro f
  have g := findings r i b k f.valid
  have boolEq (u v : Bool) {p : Prop} (h : u = true ↔ p) (j : v = true ↔ p) :
      u = v := by cases u <;> cases v <;> simp_all
  have a := g.offer.unique f.offer
  have d := g.duty
  rw [a] at d
  have e := d.unique f.duty
  have c := g.completion
  rw [e] at c
  have m := Option.some.inj (g.main.symm.trans f.main)
  have j := c.unique f.completion
  have l := boolEq _ _ g.answer f.answer
  have h := boolEq _ _ g.fact f.fact
  have t := boolEq _ _ g.time f.time
  refine ⟨f.valid,?_⟩
  have ext (u w : Report) (a : u.canOffer = w.canOffer) (d : u.mustAccept = w.mustAccept)
      (l : u.linked = w.linked) (h : u.received = w.received) (j : u.replaced = w.replaced)
      (t : u.inTime = w.inTime) (m : u.principal = w.principal) : u = w := by
    cases u
    cases w
    simp only [Report.mk.injEq]
    exact ⟨a,d,l,h,j,t,m⟩
  exact ext _ _ a e l h j t m



theorem no_tender (r i y) (p : evaluate r i = some y) (n : i.h.tender = none) :
    (y.canOffer = .yes ↔ ∃ s, Recorded i s ∧
      At i.a i.z.backup i.t i.a.d i.a.k s ∧ Window r i s) ∧
    y.mustAccept = .no ∧ y.linked = false ∧ y.received = false ∧ y.replaced = .no ∧
    (∀ v, y.effect v ≠ .ended) := by
  obtain ⟨g,rfl⟩ := (evaluate_iff ..).mp p
  refine ⟨bare_iff _ _ n,?_,?_,?_,?_,?_⟩
  · simp [report,due,Verdict.restrict,n,Option.any]
  · simp [report,acknowledged,n,Option.any]
  · simp [report,delivered,settled,n,Option.any]
  · simp [report,performance,acknowledged,Verdict.restrict,n,Option.any]
  · intro v e
    have h := (done_iff _ _ g).mp ((effect_iff ..).mp e).1
    simp [performance,acknowledged,Verdict.restrict,n,Option.any] at h

end Dogma.Optional.Demand
