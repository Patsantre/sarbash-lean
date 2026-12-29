import Dogma.ReleaseLaterChoice

set_option autoImplicit false

namespace Dogma.Redress.Release.Later
open JointAnswer (Terms Pair)
open Accepted (TypeOfSum entries parts total)
open PlaceRelease (Pact Pattern Eligible)


def two (s : Terms) : Sheet :=
  ⟨[⟨0,.penalty,s.penalty⟩,⟨1,.damages,s.damages⟩],
   fun _ k => match k with | .penalty => 0 | .damages => 1⟩

def standard (s : Terms) : Policy := { rule := s.rule, scope := s.scope }

def fine (s : Terms) : Bill := ⟨0,.penalty,s.penalty⟩
def loss (s : Terms) : Bill := ⟨1,.damages,s.damages⟩

private theorem allRows (xs : List Wire) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.filter_cons,ih]

theorem fineRows (s f t) : rows (two s) f t (fine s) = parts f t .penalty :=
  allRows _

theorem lossRows (s f t) : rows (two s) f t (loss s) = parts f t .damages :=
  allRows _

def SpecifiedAt (s : Terms) (f : Accepted.File) (t : Moment) :=
  (∀ e ∈ parts f t .penalty, e.what.fullAmount = s.penalty ∧ 0 < s.penalty) ∧
  (∀ e ∈ parts f t .damages, e.what.fullAmount = s.damages ∧ 0 < s.damages)

theorem assignedTwo (s f t) : Assigned (two s) f t ↔ SpecifiedAt s f t := by
  have list : (two s).bills = [fine s,loss s] := rfl
  have nodup : EventKeys.Unique ((two s).bills.map Bill.id) := (EventKeys.distinct_iff ..).mp rfl
  constructor
  · rintro ⟨_,_,h⟩
    constructor
    · intro e m
      obtain ⟨b,i,j,u⟩ := h e (List.mem_filter.mp m).1
      rw [list] at i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl | rfl
      · exact u
      · have a := (Accepted.part_iff ..).mp m
        have k := ((row_iff ..).mp j).2.2
        simp [loss,a.2.2.2.2.2.2.2] at k
    · intro e m
      obtain ⟨b,i,j,u⟩ := h e (List.mem_filter.mp m).1
      rw [list] at i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl | rfl
      · have a := (Accepted.part_iff ..).mp m
        have k := ((row_iff ..).mp j).2.2
        simp [fine,a.2.2.2.2.2.2.2] at k
      · exact u
  · rintro ⟨l,d⟩
    refine ⟨by rw [list]; simp,nodup,fun e m => ?_⟩
    cases k : e.what.name with
    | penalty =>
      have w : e ∈ parts f t .penalty := List.mem_filter.mpr ⟨m,by simp [k]⟩
      exact ⟨fine s,by rw [list]; simp,by rwa [fineRows],l e w⟩
    | damages =>
      have w : e ∈ parts f t .damages := List.mem_filter.mpr ⟨m,by simp [k]⟩
      exact ⟨loss s,by rw [list]; simp,by rwa [lossRows],d e w⟩

theorem prior (s f t) (h : f.decision.time.through t = true)
    (ok : SpecifiedAt s f t) : JointAnswer.Specified s f := by
  have sub (e : Wire) (k : TypeOfSum) (m : e ∈ parts f f.decision.time k) :
      e ∈ parts f t k := by
    obtain ⟨a,b,c,d,g,i,u,v⟩ := (Accepted.part_iff ..).mp m
    refine (Accepted.part_iff ..).mpr ⟨a,b,c,d,g,i,?_,v⟩
    rw [Moment.through_iff] at u h ⊢
    omega
  exact ⟨fun e g => ok.1 e (sub _ _ g),fun e g => ok.2 e (sub _ _ g)⟩

theorem portion_eq (f : Accepted.File) (h : f.goods.act.what.units = f.order.claim.units) :
    portion f = f := by simp [portion,h]

theorem frameOf (f t) (h : Accepted.Frame f t) : frame f t := by
  obtain ⟨a,b,c,d,e,g,i,j,k,l,u,w⟩ := h
  unfold frame
  rw [portion_eq _ (show (Accepted.Back.roll f t).goods.act.what.units =
    (Accepted.Back.roll f t).order.claim.units from b)]
  exact ⟨⟨a,b,c,d,e,g,i,j,k,l,Trace.ordered_subset u _,fun y m =>
    w y (List.mem_filter.mp m).1⟩,Nat.le_of_eq b⟩

theorem domain (s f t) (h : Accepted.Frame f t) :
    Facts (two s) (standard s) f t ↔ Eligible s f t ∧ SpecifiedAt s f t := by
  have n : ¬f.goods.act.what.units < f.order.claim.units := by rw [h.2.1]; exact Nat.lt_irrefl _
  rw [Facts,assignedTwo,or_iff_right n]
  constructor
  · rintro ⟨a,b,c,d,e,g⟩
    exact ⟨⟨h,b,c,prior _ _ _ (date a) d,e,g⟩,d⟩
  · rintro ⟨⟨_,b,c,_,e,g⟩,d⟩
    exact ⟨frameOf _ _ h,b,c,d,e,g⟩

def figures (s : Terms) (f : Accepted.File) (t : Moment) : Ledger :=
  ⟨s.penalty,s.damages,receivedOn (two s) f t (fine s),receivedOn (two s) f t (loss s)⟩

def wire (f : Accepted.File) (e : Wire) : Item Delivery :=
  ⟨e.uid,e.deal,e.time,⟨awardKey f e.what.name,e.what.payer,e.what.recipient,.money 1,e.what.paid⟩⟩

def wires (f : Accepted.File) (t : Moment) := (entries f t).map (wire f)



theorem atCut (s f t) :
    ledger (JointAnswer.accountFile s f) t (wires f t) = figures s f t := by
  simp only [figures,receivedOn,fineRows,lossRows]
  exact JointAnswer.exactMoney s {f with decision := {f.decision with time := t}}

theorem atDecision (s f) :
    figures s f f.decision.time = JointAnswer.book s f ∧ wires f f.decision.time = intoLedger f :=
  ⟨(atCut ..).symm,rfl⟩

theorem figures_iff (s f t) :
    whole .both .distinct (figures s f t) = true ↔ Full (two s) f t := by
  have list : (two s).bills = [fine s,loss s] := rfl
  simp only [whole,paid,figures,Full,list,List.mem_cons,List.not_mem_nil,or_false]
  simp [fine,loss,paid]
  omega

theorem bothOld (s f t) (h : Eligible s f t) :
    both (two s) f f.decision.time = Accepted.bothBefore f := by
  have pos : positiveKind (two s) .penalty = true ↔ 0 < s.penalty := by
    simp [positiveKind,two]
  have dam : positiveKind (two s) .damages = true ↔ 0 < s.damages := by
    simp [positiveKind,two]
  rw [Bool.eq_iff_iff,both,Bool.and_eq_true,Bool.and_eq_true,pos,dam,settled_iff,
    ← figures_iff,(atDecision s f).1,JointAnswer.settled_iff,PlaceRelease.both_iff s f t h,and_assoc]

private theorem orderedWires (f : Accepted.File) (xs : List Wire)
    (h : Trace.Admissible xs) : Trace.Admissible (xs.map (wire f)) := by
  induction h with
  | nil => exact .nil
  | cons a ys _ sep ih =>
    refine .cons _ _ ih ?_
    intro b m
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp m
    exact sep w j

theorem permitted (s f t) (h : Accepted.Frame f t) :
    Permitted (JointAnswer.accountFile s f) t (wires f t) := by
  obtain ⟨g,a,b,c,d,_,k⟩ := JointAnswer.permitted s f t h
  obtain ⟨_,_,_,_,_,_,_,_,_,u,tr,_⟩ := h
  refine ⟨?_,a,b,c,d,orderedWires _ _ (Trace.ordered_subset tr _),k⟩
  rw [Moment.through_iff] at g u ⊢
  omega

theorem moneyAtCut (v s f t b) (h : Accepted.Frame f t) (j : SpecifiedAt s f t) :
    (∃ a ∈ (review v (two s) (standard s) f t).cases,
      a.current.tender.paymentReleases = b) ↔
    Eligible s f t ∧
      (released .both .distinct (JointAnswer.accountFile s f) t (wires f t)).allows b = true := by
  have eq : ordinary (JointAnswer.accountFile s f).arrangement
      (JointAnswer.accountFile s f).incident (JointAnswer.accountFile s f).main =
      (s.rule == Rule.replace) := by simp [ordinary,JointAnswer.accountFile,saleWithFault]
  have post (r e : Bool) :
      (make v (two s) (standard s) f t r e).current.tender.paymentReleases =
        (s.rule == Rule.replace && whole .both .distinct (figures s f t) && e) := by
    rw [Bool.eq_iff_iff]
    simp only [make,snapshot,release_iff,Authorized,standard,Elected,Horizon.time,
      Bool.and_eq_true,beq_iff_eq,figures_iff,and_true]
    exact ⟨fun ⟨⟨a,c⟩,g⟩ => ⟨⟨a,g⟩,c⟩,fun ⟨⟨a,g⟩,c⟩ => ⟨⟨a,c⟩,g⟩⟩
  rw [versions,eq,atCut,and_iff_right (permitted _ _ _ h)]
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨q,r,e,_,he,rfl⟩ := (generated_iff ..).mp m
    exact ⟨((domain _ _ _ h).mp q).1,e,he,(post r e).symm⟩
  · rintro ⟨ok,e,he,k⟩
    obtain ⟨r,hr⟩ := PlaceRelease.possible _ ok.2.2.2.2.2
    exact ⟨_,(generated_iff ..).mpr ⟨(domain _ _ _ h).mpr ⟨ok,j⟩,r,e,hr,he,rfl⟩,(post r e).trans k⟩


theorem initialEq (v s f t r e) (h : Eligible s f t) :
    (make v (two s) (standard s) f t r e).initial.tender =
      PlaceRelease.scenario v s f r e := by
  have wrong : Accepted.conforms f = false := Bool.eq_false_iff.mpr
    (fun w => PlaceRelease.improper f t h.1 h.2.2.1 ((Accepted.conforms_iff ..).mp w))
  have cls : base v f.faulty r (Accepted.bothBefore f) = Accepted.classify v f r := by
    simp only [Accepted.classify,h.2.1,wrong]
    cases v <;> cases r <;> cases f.faulty <;> cases Accepted.bothBefore f <;> rfl
  have paidEq : settled (two s) f f.decision.time = whole .both .distinct (JointAnswer.book s f) := by
    rw [Bool.eq_iff_iff,settled_iff,← figures_iff,(atDecision s f).1]
  have yes : (choice (standard s) f e == Chattel.Election.value) = (s.rule == Rule.replace && e) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,choice_iff]
    simp [Authorized,standard,Elected]
  have toDate (u : Horizon) : u.time f f.decision.time = f.decision.time := by cases u <;> rfl
  simp only [make,snapshot,stage,toDate,bothOld s f t h,cls,yes,paidEq,
    PlaceRelease.scenario,Accepted.consequence,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]



theorem project_iff (v s f t z) (h : Accepted.Frame f t) (j : SpecifiedAt s f t) :
    (∃ a ∈ (review v (two s) (standard s) f t).cases, a.initial.tender = z) ↔
      z ∈ (PlaceRelease.review v (some s) f t).joint.cases := by
  change _ ↔ z ∈ (PlaceRelease.study v (some s) f t).cases
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨q,r,e,hr,he,rfl⟩ := (generated_iff ..).mp m
    have ok := ((domain _ _ _ h).mp q).1
    rw [initialEq v s f t r e ok]
    exact PlaceRelease.realizes v s f t r e ok hr he
  · intro m
    have ok := ((PlaceRelease.study_iff ..).mp m).1
    obtain ⟨_,law,e,he,pay⟩ := (PlaceRelease.study_iff ..).mp m
    have act : z.act = Accepted.consequence v f z.act.finalReceipt := by
      have a := (Accepted.answer_iff ..).mpr law
      rw [Accepted.answers,if_pos ((Accepted.entered_iff ..).mpr h),List.mem_map] at a
      obtain ⟨r,_,eq⟩ := a
      rw [← eq]; rfl
    have eq : PlaceRelease.scenario v s f z.act.finalReceipt e = z := by
      have b : (s.rule == Rule.replace && whole .both .distinct (JointAnswer.book s f) && e) =
          z.paymentReleases := by
        rw [Bool.eq_iff_iff,pay]
        simp [JointAnswer.settled_iff,and_assoc]
      rw [PlaceRelease.scenario,b,← act]
    exact ⟨_,(generated_iff ..).mpr ⟨(domain _ _ _ h).mpr ⟨ok,j⟩,
      z.act.finalReceipt,e,law.2.1,he,rfl⟩,(initialEq _ _ _ _ _ _ ok).trans eq⟩

theorem figureLink (v s f t) (h : Eligible s f t) :
    (PlaceRelease.review v (some s) f t).joint.figures = some (figures s f f.decision.time) ∧
    (PlaceRelease.review v (some s) f t).joint.money = some (JointAnswer.fromMoney s f) ∧
    (figures s f t).forFine = (figures s f f.decision.time).forFine +
      total (later (two s) f t (fine s)) ∧
    (figures s f t).forLoss = (figures s f f.decision.time).forLoss +
      total (later (two s) f t (loss s)) := by
  obtain ⟨a,b⟩ := PlaceRelease.ledger v s f t h
  have u := date (frameOf f t h.1)
  refine ⟨?_,b,splitMoney _ _ _ _ u,splitMoney _ _ _ _ u⟩
  rw [(atDecision s f).1,JointAnswer.exactMoney]
  exact a



theorem stable (v s p f t a) (m : a ∈ (review v s p f t).cases)
    (noneLater : ∀ b ∈ s.bills, total (later s f t b) = 0) :
    a.current = a.initial := by
  obtain ⟨ok,r,e,_,_,rfl⟩ := (generated_iff ..).mp m
  have g : settled s f t = settled s f f.decision.time := by
    rw [Bool.eq_iff_iff,settled_iff,settled_iff]
    refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => ?_
    rw [splitMoney _ _ _ _ (date ok.1),noneLater b hb,Nat.add_zero]
  cases i : p.payUntil <;> cases k : p.qualityAt <;>
    simp only [make,snapshot,stage,i,k,Horizon.time,both,g]



structure Clause where
  pact : Pact
  shortage : List Pattern := []
  mode : Mode := .automatic
  payUntil : Horizon := .observation
  qualityAt : Horizon := .observation
  reach : Reach := .tender
  deriving Repr, DecidableEq

def Clause.policy (c : Clause) (f : Accepted.File) (a : Bool) :=
  byPact c.pact c.shortage f a c.mode c.payUntil c.qualityAt c.reach

def investigate (v : Accepted.View) (s : Sheet) (c : Clause) (f : Accepted.File) (t : Moment) :=
  c.pact.existsForParties.options.map fun a => (a,review v s (c.policy f a) f t)



def inquire (v : Accepted.View) (c : Clause) (f : Accepted.File) (t : Moment) :=
  investigate v (two (c.pact.terms f false)) c f t

theorem investigate_iff (v s c f t a z) :
    (∃ w, (a,w) ∈ investigate v s c f t ∧ z ∈ w.cases) ↔
    c.pact.existsForParties.allows a = true ∧ Lawful v s (c.policy f a) f t z := by
  simp only [investigate,List.mem_map,Prod.mk.injEq,Evidence.option_iff]
  constructor
  · rintro ⟨w,⟨b,k,rfl,rfl⟩,j⟩
    exact ⟨k,(review_iff ..).mp j⟩
  · rintro ⟨k,j⟩
    exact ⟨_,⟨a,k,rfl,rfl⟩,(review_iff ..).mpr j⟩



theorem replacement_iff (v s c f t) :
    (∃ a w, (a,w) ∈ investigate v s c f t ∧
      ∃ z ∈ w.cases, z.current.tender.paymentReleases = true) ↔
    c.pact.existsForParties.allows true = true ∧ Facts s (c.policy f true) f t ∧
      c.pact.deal = f.order.claim.deal ∧ c.pact.debt = f.order.claim.key ∧
      (∃ ok, (PlaceRelease.place f).allows ok = true ∧
        Pattern.mk (!ok) (Accepted.late f) f.faulty ∈
          (if f.goods.act.what.units < f.order.claim.units then c.shortage else c.pact.patterns)) ∧
      Elected c.mode f ∧ Full s f (c.payUntil.time f t) := by
  have title (a : Bool) := title_iff c.pact c.shortage f a c.mode c.payUntil c.qualityAt c.reach
  constructor
  · rintro ⟨a,w,m,z,j,k⟩
    obtain ⟨yes,h⟩ := (investigate_iff ..).mp ⟨w,m,j⟩
    obtain ⟨ok,he,_,_,r,_,_,u⟩ := h
    obtain ⟨⟨rule,cov,pick⟩,paid⟩ := u.1.2.2.2.2.2.2.mp k
    have g : right (c.policy f a) z.scope = true := by simp [right,rule,cov]
    obtain ⟨rfl,d,b,area⟩ := (title a).mp ⟨_,he,g⟩
    exact ⟨yes,ok,d,b,area,pick,paid⟩
  · rintro ⟨yes,ok,d,b,area,pick,paid⟩
    obtain ⟨e,he,g⟩ := (title true).mpr ⟨rfl,d,b,area⟩
    simp only [right,Bool.and_eq_true,beq_iff_eq] at g
    obtain ⟨r,hr⟩ := PlaceRelease.possible _ ok.2.2.2.2.2
    let p := c.policy f true
    have m : make v s p f t r e ∈ (review v s p f t).cases :=
      (generated_iff ..).mpr ⟨ok,r,e,hr,he,rfl⟩
    exact ⟨true,_,List.mem_map.mpr ⟨true,(Evidence.option_iff ..).mpr yes,rfl⟩,
      _,m,(release_iff ..).mpr ⟨⟨g.1,g.2,pick⟩,paid⟩⟩

theorem forceLimit (v s p f t a) (m : a ∈ (review v s p f t).cases) :
    (a.initial.tender.paymentReleases = false ∧ a.current.tender.paymentReleases = true) ↔
      a.route = .value ∧ p.payUntil = .observation ∧
      ¬Full s f f.decision.time ∧ Full s f t := by
  obtain ⟨_,g,k,_⟩ := sameChoice _ _ _ _ _ _ m
  rw [Bool.eq_false_iff,Ne,g,k]
  cases p.payUntil <;> simp only [Horizon.time]
  · simp
  · constructor
    · rintro ⟨n,h,u⟩
      exact ⟨h,trivial,fun q => n ⟨h,q⟩,u⟩
    · rintro ⟨h,_,n,u⟩
      exact ⟨fun a => n a.2,h,u⟩

theorem effect_iff (v s p f t a) (m : a ∈ (review v s p f t).cases) :
    a.newRelease = true ↔ a.initial.debt = .remains ∧
      (f.goods.act.what.units = f.order.claim.units ∨ p.reach = .entire) ∧
      Authorized p f a.scope ∧ Full s f (p.payUntil.time f t) := by
  obtain ⟨ok,_,_,_,_,_,_,y⟩ := (review_iff ..).mp m
  have fin := y.1.2.2.2.2.2.2
  have le := ok.1.2
  simp only [Answer.newRelease,Bool.and_eq_true,beq_iff_eq,y.2.1,(original_iff ..).1,fin]
  constructor
  · rintro ⟨⟨i,⟨g,_⟩⟩,h⟩
    exact ⟨i,g.imp (fun u => Nat.le_antisymm le u) And.left,h⟩
  · rintro ⟨i,k,h⟩
    exact ⟨⟨i,k.imp (fun eq => Nat.le_of_eq eq.symm) (fun q => ⟨q,h⟩),.inr h⟩,h⟩



theorem shortBalance (v s p f t a) (m : a ∈ (review v s p f t).cases)
    (lt : f.goods.act.what.units < f.order.claim.units) (k : p.reach = .tender) :
    a.initial.debt = .remains ∧ a.current.debt = .remains ∧
    (a.current.tender.obligation = .ended →
      a.current.units = some (f.order.claim.units - f.goods.act.what.units)) := by
  obtain ⟨_,_,_,_,_,_,x,y⟩ := (review_iff ..).mp m
  have g (z : Pair) : original f p z = .remains :=
    (original_iff ..).2.mpr (.inl ⟨lt,by simp [k]⟩)
  refine ⟨x.2.1.trans (g _),y.2.1.trans (g _),fun h => ?_⟩
  simp [y.2.2,openUnits,h,outstanding,k]



private theorem restrictTrace (xs : List Wire) (a b : Moment) (ab : a.through b = true) :
    ((xs.filter fun w => w.time.through b).filter fun w => w.time.through a) =
      xs.filter fun w => w.time.through a := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    by_cases g : w.time.through a = true
    · have h : w.time.through b = true := by
        simp only [Moment.through_iff] at g ab ⊢
        omega
      simp [List.filter_cons,g,h,ih]
    cases h : w.time.through b <;> simp [List.filter_cons,g,h,ih]

theorem earlierFacts (s p f t) (h : Facts s p f t) : Facts s p f f.decision.time := by
  have d := date h.1
  have sub (w : Wire) (m : w ∈ (Accepted.Back.roll f f.decision.time).awards) :
      w ∈ (Accepted.Back.roll f t).awards := by
    obtain ⟨a,g⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨a,?_⟩
    simp only [Moment.through_iff] at g d ⊢
    omega
  have tr : Trace.Admissible (Accepted.Back.roll f f.decision.time).awards := by
    rw [Accepted.Back.roll,← restrictTrace f.awards f.decision.time t d]
    obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,ord,_⟩,_⟩,_⟩ := h
    exact Trace.ordered_subset ord _
  obtain ⟨⟨⟨a,b,c,e,g,i,j,k,l,_,_,w⟩,le⟩,o,bad,⟨ne,nodup,all⟩,u,v⟩ := h
  have dateOk : f.decision.time.through f.decision.time = true := by simp [Moment.through]
  refine ⟨⟨⟨a,b,c,e,g,i,j,k,l,dateOk,tr,fun z m => w z (sub z m)⟩,le⟩,o,bad,
    ⟨ne,nodup,?_⟩,u,v⟩
  intro z m
  have mem : z ∈ entries f t := by
    obtain ⟨n,yes⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨n,?_⟩
    simp only [Accepted.relevant,Bool.and_eq_true,Moment.through_iff] at yes ⊢
    rw [Moment.through_iff] at d
    exact ⟨yes.1,by have := yes.2; omega⟩
  obtain ⟨q,hq,mq,amount⟩ := all z mem
  exact ⟨q,hq,(row_iff ..).mpr ⟨m,((row_iff ..).mp mq).2⟩,amount⟩

def Answer.atDecision (a : Answer) : Answer := {a with current := a.initial}



theorem history_iff (v s p f t b) (h : Facts s p f t) :
    (∃ a ∈ (review v s p f t).cases, a.atDecision = b) ↔
    b ∈ (review v s p f f.decision.time).cases := by
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨_,r,e,hr,he,rfl⟩ := (generated_iff ..).mp m
    exact (generated_iff ..).mpr ⟨earlierFacts _ _ _ _ h,r,e,hr,he,rfl⟩
  · intro m
    obtain ⟨_,r,e,hr,he,rfl⟩ := (generated_iff ..).mp m
    exact ⟨_,(generated_iff ..).mpr ⟨h,r,e,hr,he,rfl⟩,rfl⟩



theorem entitlement_iff (v s c f t) :
    (∃ a w, (a,w) ∈ investigate v s c f t ∧ ∃ z ∈ w.cases, z.entitled = true) ↔
    c.pact.existsForParties.allows true = true ∧ Facts s (c.policy f true) f t ∧
      c.pact.deal = f.order.claim.deal ∧ c.pact.debt = f.order.claim.key ∧
      ∃ ok, (PlaceRelease.place f).allows ok = true ∧
        Pattern.mk (!ok) (Accepted.late f) f.faulty ∈
          (if f.goods.act.what.units < f.order.claim.units then c.shortage else c.pact.patterns) := by
  have title (a : Bool) := title_iff c.pact c.shortage f a c.mode c.payUntil c.qualityAt c.reach
  constructor
  · rintro ⟨a,w,m,z,j,k⟩
    obtain ⟨yes,ok,he,h,_⟩ := (investigate_iff ..).mp ⟨w,m,j⟩
    have g : right (c.policy f a) z.scope = true := by
      rw [right,Bool.and_eq_true,beq_iff_eq]; exact h.mp k
    obtain ⟨rfl,d⟩ := (title a).mp ⟨_,he,g⟩
    exact ⟨yes,ok,d⟩
  · rintro ⟨yes,ok,d⟩
    obtain ⟨e,he,g⟩ := (title true).mpr ⟨rfl,d⟩
    obtain ⟨r,hr⟩ := PlaceRelease.possible _ ok.2.2.2.2.2
    have m : make v s (c.policy f true) f t r e ∈ (review v s (c.policy f true) f t).cases :=
      (generated_iff ..).mpr ⟨ok,r,e,hr,he,rfl⟩
    exact ⟨true,_,List.mem_map.mpr ⟨true,(Evidence.option_iff ..).mpr yes,rfl⟩,_,m,g⟩

end Dogma.Redress.Release.Later
