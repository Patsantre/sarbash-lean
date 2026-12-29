import Dogma.ReleaseLaterMoney
import Dogma.ChattelOrder

set_option autoImplicit false
namespace Dogma.Redress.Release.Later
open PlaceRelease (Pact Pattern)
open Chattel (Election)
open JointAnswer (Pair)




structure Declaration where
  byWhom : Person
  deal : Deal
  debt : Key
  event : Key
  decision : Key
  time : Moment
  route : Election
  deriving Repr, DecidableEq

inductive Holder where | debtor | creditor deriving Repr, DecidableEq
inductive Mode where
  | automatic
  | election (holder : Holder) (paper : Option Declaration)
  deriving Repr, DecidableEq



inductive Horizon where | decision | observation deriving Repr, DecidableEq
inductive Reach where | tender | entire deriving Repr, DecidableEq

structure Policy where
  rule : Rule
  scope : Evidence
  mode : Mode := .automatic
  payUntil : Horizon := .observation
  qualityAt : Horizon := .observation
  reach : Reach := .tender
  deriving Repr, DecidableEq

def holder (h : Holder) (f : Accepted.File) :=
  match h with
  | .debtor => f.order.claim.debtor
  | .creditor => f.order.claim.creditor

def declaration (h : Holder) (f : Accepted.File) (k : Election) : Declaration :=
  ⟨holder h f,f.order.claim.deal,f.order.claim.key,f.goods.act.uid,f.decision.uid,f.decision.time,k⟩

def selects (m : Mode) (f : Accepted.File) :=
  match m with
  | .automatic => true
  | .election h w => w == some (declaration h f .value)

def Elected (m : Mode) (f : Accepted.File) : Prop :=
  match m with
  | .automatic => True
  | .election h w => ∃ d, w = some d ∧ d.byWhom = holder h f ∧
    d.deal = f.order.claim.deal ∧ d.debt = f.order.claim.key ∧
    d.event = f.goods.act.uid ∧ d.decision = f.decision.uid ∧
    d.time = f.decision.time ∧ d.route = .value

theorem selects_iff (m f) : selects m f = true ↔ Elected m f := by
  cases m with
  | automatic => exact iff_of_true rfl trivial
  | election h w =>
    cases w with
    | none => simp [selects,Elected]
    | some d => cases d; simp [selects,Elected,declaration]

def right (p : Policy) (scope : Bool) := p.rule == Rule.replace && scope

def choice (p : Policy) (f : Accepted.File) (scope : Bool) :=
  if right p scope && selects p.mode f then Election.value else Election.delivery

def Authorized (p : Policy) (f : Accepted.File) (e : Bool) :=
  p.rule = .replace ∧ e = true ∧ Elected p.mode f

theorem choice_iff (p f e) : choice p f e = .value ↔ Authorized p f e := by
  simp [choice,right,Authorized,selects_iff,and_assoc]

def short (f : Accepted.File) := decide (f.goods.act.what.units < f.order.claim.units)



def applicablePact (c : Pact) (ps : List Pattern) (f : Accepted.File) : Pact :=
  if short f then {c with patterns := ps} else c

def byPact (c : Pact) (ps : List Pattern) (f : Accepted.File) (existsPact : Bool)
    (m : Mode := .automatic) (limit : Horizon := .observation)
    (quality : Horizon := .observation) (extent : Reach := .tender) : Policy :=
  let z := (applicablePact c ps f).terms f existsPact
  ⟨z.rule,z.scope,m,limit,quality,extent⟩

theorem title_iff (c ps f a m u q k) :
    (∃ e, (byPact c ps f a m u q k).scope.allows e = true ∧
      right (byPact c ps f a m u q k) e = true) ↔
    a = true ∧ c.deal = f.order.claim.deal ∧ c.debt = f.order.claim.key ∧
      ∃ ok, (PlaceRelease.place f).allows ok = true ∧
        Pattern.mk (!ok) (Accepted.late f) f.faulty ∈
          (if f.goods.act.what.units < f.order.claim.units then ps else c.patterns) := by
  cases a
  · simp [byPact,Pact.terms,right]
  · have eq := PlaceRelease.scope_iff (applicablePact c ps f) f
    simp only [byPact,Pact.terms,right,if_true,Bool.and_eq_true,beq_iff_eq,true_and,
      exists_eq_right,eq]
    by_cases h : f.goods.act.what.units < f.order.claim.units <;>
      simp [applicablePact,short,h]




def portion (f : Accepted.File) : Accepted.File :=
  {f with order := {f.order with claim := {f.order.claim with units := f.goods.act.what.units}}}

def frame (f : Accepted.File) (t : Moment) :=
  Accepted.Frame (portion (Accepted.Back.roll f t)) t ∧ f.goods.act.what.units ≤ f.order.claim.units

def ready (f : Accepted.File) (t : Moment) :=
  Accepted.entered (portion (Accepted.Back.roll f t)) t &&
  decide (f.goods.act.what.units ≤ f.order.claim.units)

theorem ready_iff (f t) : ready f t = true ↔ frame f t := by
  simp only [ready,frame,Bool.and_eq_true,Accepted.entered_iff,decide_eq_true_eq]

theorem date {f t} (h : frame f t) : f.decision.time.through t = true := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,a,_⟩,_⟩ := h
  exact a

theorem oneVisible {s : Sheet} {f t} (h : frame f t) (ok : Assigned s f t)
    {b c : Bill} {w z : Wire} (hb : b ∈ s.bills) (hc : c ∈ s.bills)
    (hw : w ∈ rows s f t b) (hz : z ∈ rows s f t c) (eq : w.uid = z.uid) :
    w = z ∧ b = c := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,tr,_⟩,_⟩ := h
  have mem (d : Bill) (e : Wire) (m : e ∈ rows s f t d) :
      e ∈ (Accepted.Back.roll f t).awards := by
    obtain ⟨a,_,_,_,_,_,u,_⟩ := (Accepted.part_iff ..).mp (List.mem_filter.mp m).1
    exact List.mem_filter.mpr ⟨a,u⟩
  have same := Trace.unique_id tr (mem b w hw) (mem c z hz) eq
  subst z
  exact ⟨rfl,uniqueBill ok.2.1 hb hc
    (((row_iff ..).mp hw).2.1.symm.trans ((row_iff ..).mp hz).2.1)⟩

def Facts (s : Sheet) (p : Policy) (f : Accepted.File) (t : Moment) :=
  frame f t ∧ f.otherGround = false ∧
    (f.goods.act.what.units < f.order.claim.units ∨ PlaceRelease.Deviation f) ∧
    Assigned s f t ∧ p.scope ≠ .conflict ∧ f.decision.what.finalReceipt ≠ .conflict

def check (s : Sheet) (p : Policy) (f : Accepted.File) (t : Moment) : JointAnswer.Check :=
  if !f.decision.time.through t then .premature
  else if !ready f t then .malformed
  else if f.otherGround then .otherGround
  else if !(short f || PlaceRelease.grade f == .no) then .outside
  else if s.bills.isEmpty then .missingAssessment
  else if !matched s f t then .mismatched
  else if p.scope == .conflict || f.decision.what.finalReceipt == .conflict then .contradiction
  else .ok

theorem check_iff (s p f t) : check s p f t = .ok ↔ Facts s p f t := by
  have g : (short f || PlaceRelease.grade f == .no) = true ↔
      f.goods.act.what.units < f.order.claim.units ∨ PlaceRelease.Deviation f := by
    simp only [short,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,PlaceRelease.grade_no_iff]
  constructor
  · intro h
    unfold check at h
    repeat' first | contradiction | split at h
    rename_i _ a b c _ d e
    simp only [Bool.not_eq_true',Bool.not_eq_false',Bool.or_eq_true,beq_iff_eq,not_or] at e
    have yes (w : Bool) (j : ¬(!w) = true) : w = true := by cases w <;> simp at j ⊢
    exact ⟨(ready_iff ..).mp (yes _ a),Bool.eq_false_iff.mpr b,g.mp (yes _ c),
      (matched_iff ..).mp (yes _ d),e⟩
  · rintro ⟨a,b,d,j,u,v⟩
    have ne : s.bills.isEmpty = false := by
      have n := j.1
      cases k : s.bills <;> simp_all [List.isEmpty]
    simp [check,date a,(ready_iff ..).mpr a,b,g.mpr d,ne,(matched_iff ..).mpr j,u,v]



def base (v : Accepted.View) (fault r paid : Bool) : Accepted.State :=
  match v with
  | .quotation => .noConclusion
  | .acceptance => if r then .ended else .remains
  | .qualitySurvives =>
    if !r then .remains else if !fault then .ended
    else if paid then .remains else .noConclusion

theorem base_iff (v fault r paid) :
    (base v fault r paid = .ended ↔
      r = true ∧ (v = .acceptance ∨ v = .qualitySurvives ∧ fault = false)) ∧
    (base v fault r paid = .remains ↔
      (r = false ∧ v ≠ .quotation) ∨ v = .qualitySurvives ∧ fault = true ∧ paid = true) := by
  cases v <;> cases fault <;> cases r <;> cases paid <;> decide

def Horizon.time (h : Horizon) (f : Accepted.File) (t : Moment) :=
  match h with | .decision => f.decision.time | .observation => t

def stage (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File)
    (u : Moment) (r e : Bool) : Pair :=
  ⟨⟨base v f.faulty r (both s f (p.qualityAt.time f u)),Accepted.late f,
     f.faulty,both s f u,r⟩,
    choice p f e == Election.value && settled s f (p.payUntil.time f u)⟩

theorem release_iff (v s p f u r e) :
    (stage v s p f u r e).paymentReleases = true ↔
      Authorized p f e ∧ Full s f (p.payUntil.time f u) := by
  simp only [stage,Bool.and_eq_true,beq_iff_eq,choice_iff,settled_iff]



def outstanding (f : Accepted.File) (p : Policy) (z : Pair) :=
  if p.reach == .entire && z.paymentReleases then 0
  else f.order.claim.units - f.goods.act.what.units

def openUnits (f : Accepted.File) (p : Policy) (z : Pair) : Option Nat :=
  match z.obligation with
  | .ended => some (outstanding f p z)
  | .remains => some f.order.claim.units
  | .noConclusion => none

def original (f : Accepted.File) (p : Policy) (z : Pair) : Accepted.State :=
  if outstanding f p z = 0 then z.obligation else .remains

theorem original_iff (f p z) :
    (original f p z = .ended ↔
      (f.order.claim.units ≤ f.goods.act.what.units ∨
        p.reach = .entire ∧ z.paymentReleases = true) ∧
      (z.act.original = .ended ∨ z.paymentReleases = true)) ∧
    (original f p z = .remains ↔
      (f.goods.act.what.units < f.order.claim.units ∧
        ¬(p.reach = .entire ∧ z.paymentReleases = true)) ∨
      z.act.original = .remains ∧ z.paymentReleases = false) := by
  have k : outstanding f p z = 0 ↔ f.order.claim.units ≤ f.goods.act.what.units ∨
      p.reach = .entire ∧ z.paymentReleases = true := by
    simp only [outstanding,Bool.and_eq_true,beq_iff_eq]
    split <;> simp_all [Nat.sub_eq_zero_iff_le]
  have dual : (f.goods.act.what.units < f.order.claim.units ∧
      ¬(p.reach = .entire ∧ z.paymentReleases = true)) ↔ outstanding f p z ≠ 0 := by
    rw [Ne,k,not_or,Nat.not_le]
  rw [dual,← k]
  by_cases h : outstanding f p z = 0
  · cases u : z.paymentReleases <;> simp [original,h,Pair.obligation,u]
  · simp [original,h]





def AtDate (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File)
    (u : Moment) (r e : Bool) (z : Pair) :=
  z.act.finalReceipt = r ∧ z.act.late = f.order.due.earlier f.goods.act.time ∧
  z.act.qualityIssue = f.faulty ∧ (z.act.paidBoth = true ↔ BothPaid s f u) ∧
  (z.act.original = .ended ↔
    r = true ∧ (v = .acceptance ∨ v = .qualitySurvives ∧ f.faulty = false)) ∧
  (z.act.original = .remains ↔ (r = false ∧ v ≠ .quotation) ∨
    v = .qualitySurvives ∧ f.faulty = true ∧ BothPaid s f (p.qualityAt.time f u)) ∧
  (z.paymentReleases = true ↔ Authorized p f e ∧ Full s f (p.payUntil.time f u))

theorem stage_iff (v s p f u r e z) : stage v s p f u r e = z ↔ AtDate v s p f u r e z := by
  have a := base_iff v f.faulty r (both s f (p.qualityAt.time f u))
  simp only [AtDate,← both_iff,← a.1,← a.2,← release_iff v s p f u r e]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  · rcases z with ⟨⟨o,l,q,b,c⟩,w⟩
    dsimp only
    rintro ⟨rfl,rfl,rfl,hb,he,hr,hw⟩
    have state : o = base v f.faulty c (both s f (p.qualityAt.time f u)) := by
      cases o <;> cases g : base v f.faulty c (both s f (p.qualityAt.time f u)) <;>
        simp [g] at he hr ⊢
    rw [state,Bool.eq_iff_iff.mpr hb,Bool.eq_iff_iff.mpr hw]
    rfl

structure Snapshot where
  tender : Pair
  debt : Accepted.State
  units : Option Nat
  deriving DecidableEq, Repr

def snapshot (f : Accepted.File) (p : Policy) (z : Pair) : Snapshot :=
  ⟨z,original f p z,openUnits f p z⟩

structure Answer where
  scope : Bool
  entitled : Bool
  route : Election
  initial : Snapshot
  current : Snapshot
  deriving DecidableEq, Repr



def Answer.newRelease (a : Answer) :=
  a.initial.debt == .remains && a.current.debt == .ended && a.current.tender.paymentReleases

def make (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File)
    (t : Moment) (r e : Bool) : Answer :=
  ⟨e,right p e,choice p f e,
    snapshot f p (stage v s p f f.decision.time r e),
    snapshot f p (stage v s p f t r e)⟩

structure Report where
  status : JointAnswer.Check
  inspection : Quality.Report
  atDecision : Moment
  asOf : Moment
  lines : List Line
  cases : List Answer
  deriving Repr, DecidableEq


def review (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File) (t : Moment) :=
  let k := check s p f t
  let xs := if k = .ok then
      f.decision.what.finalReceipt.options.bind fun r => p.scope.options.map (make v s p f t r)
    else []
  Report.mk k (Quality.inspect .alternative f.order f.goods) f.decision.time t
    (if ready f t && matched s f t then statement s f t else []) xs

def Recorded (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File)
    (u : Moment) (r e : Bool) (x : Snapshot) :=
  AtDate v s p f u r e x.tender ∧ x.debt = original f p x.tender ∧
    x.units = openUnits f p x.tender

theorem recorded_iff (v s p f u r e x) :
    snapshot f p (stage v s p f u r e) = x ↔ Recorded v s p f u r e x := by
  cases x
  simp only [Recorded,← stage_iff,snapshot,Snapshot.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

def Lawful (v : Accepted.View) (s : Sheet) (p : Policy) (f : Accepted.File) (t : Moment)
    (a : Answer) :=
  Facts s p f t ∧ p.scope.allows a.scope = true ∧
  (a.entitled = true ↔ p.rule = .replace ∧ a.scope = true) ∧
  (a.route = .value ↔ Authorized p f a.scope) ∧
  ∃ r, f.decision.what.finalReceipt.allows r = true ∧
    Recorded v s p f f.decision.time r a.scope a.initial ∧ Recorded v s p f t r a.scope a.current

theorem generated_iff (v s p f t a) : a ∈ (review v s p f t).cases ↔
    Facts s p f t ∧ ∃ r e, f.decision.what.finalReceipt.allows r = true ∧
      p.scope.allows e = true ∧ make v s p f t r e = a := by
  simp only [review,← check_iff]
  split
  · next h =>
    simp only [Joint.collect,List.mem_map,Evidence.option_iff,h,true_and]
    exact ⟨fun ⟨r,g,e,k,j⟩ => ⟨r,e,g,k,j⟩,fun ⟨r,e,g,k,j⟩ => ⟨r,g,e,k,j⟩⟩
  · next h => simp [h]

theorem review_iff (v s p f t a) :
    a ∈ (review v s p f t).cases ↔ Lawful v s p f t a := by
  rw [generated_iff]
  constructor
  · rintro ⟨ok,r,e,hr,he,rfl⟩
    exact ⟨ok,he,by simp only [make,right,Bool.and_eq_true,beq_iff_eq],choice_iff ..,r,hr,
      (recorded_iff ..).mp rfl,(recorded_iff ..).mp rfl⟩
  · rcases a with ⟨e,b,c,x,y⟩
    simp only [Lawful,← recorded_iff,← choice_iff]
    rintro ⟨ok,he,hb,hc,r,hr,rfl,rfl⟩
    have w : c = choice p f e := by
      cases c <;> cases eq : choice p f e <;> simp_all
    have g : b = right p e := by rw [Bool.eq_iff_iff]; simpa [right] using hb
    exact ⟨ok,r,e,hr,he,by rw [g,w]; rfl⟩

theorem complete (v s p f t) : (∃ a, a ∈ (review v s p f t).cases) ↔ Facts s p f t := by
  constructor
  · rintro ⟨a,m⟩
    exact ((review_iff ..).mp m).1
  · intro h
    obtain ⟨r,g⟩ := PlaceRelease.possible _ h.2.2.2.2.2
    obtain ⟨e,k⟩ := PlaceRelease.possible _ h.2.2.2.2.1
    exact ⟨_,(generated_iff ..).mpr ⟨h,r,e,g,k,rfl⟩⟩

theorem lines_iff (v s p f t a) (m : a ∈ (review v s p f t).cases) (z) :
    z ∈ (review v s p f t).lines ↔
      z.bill ∈ s.bills ∧ Balances z.bill.face (receivedOn s f f.decision.time z.bill) z.initial ∧
      z.added = Accepted.total (later s f t z.bill) ∧ Balances z.bill.face (receivedOn s f t z.bill) z.current := by
  have h := ((review_iff ..).mp m).1
  simp only [review,(ready_iff ..).mpr h.1,(matched_iff ..).mpr h.2.2.2.1,
    Bool.true_and,if_true,statement_iff]

theorem sameChoice (v s p f t a) (m : a ∈ (review v s p f t).cases) :
    a.initial.tender.act.finalReceipt = a.current.tender.act.finalReceipt ∧
    (a.initial.tender.paymentReleases = true ↔
      a.route = .value ∧ Full s f f.decision.time) ∧
    (a.current.tender.paymentReleases = true ↔
      a.route = .value ∧ Full s f (p.payUntil.time f t)) ∧
    (a.current.tender.act.paidBoth = true ↔ BothPaid s f t) := by
  obtain ⟨_,_,_,k,r,_,x,y⟩ := (review_iff ..).mp m
  have g : p.payUntil.time f f.decision.time = f.decision.time := by cases p.payUntil <;> rfl
  rw [k]
  have xpay := x.1.2.2.2.2.2.2
  rw [g] at xpay
  exact ⟨x.1.1.trans y.1.1.symm,xpay,y.1.2.2.2.2.2.2,y.1.2.2.2.1⟩

theorem usual (v s p f t a) (m : a ∈ (review v s p f t).cases) (h : p.rule ≠ .replace) :
    a.entitled = false ∧ a.route = .delivery ∧
    a.initial.tender.paymentReleases = false ∧ a.current.tender.paymentReleases = false ∧
    a.current.tender.obligation = a.current.tender.act.original := by
  obtain ⟨_,r,e,_,_,rfl⟩ := (generated_iff ..).mp m
  simp [make,snapshot,stage,Pair.obligation,choice,right,h]

theorem noRevival (v s p f t a) (m : a ∈ (review v s p f t).cases)
    (h : a.initial.debt = .ended) : a.current.debt = .ended ∧ a.newRelease = false := by
  obtain ⟨ok,_,_,_,r,_,x,y⟩ := (review_iff ..).mp m
  have k := sameChoice _ _ _ _ _ _ m
  have pay : a.initial.tender.paymentReleases = true → a.current.tender.paymentReleases = true := by
    intro g
    obtain ⟨j,b⟩ := k.2.1.mp g
    apply k.2.2.1.mpr
    refine ⟨j,?_⟩
    cases p.payUntil
    · exact b
    · exact carried _ _ _ (date ok.1) b
  refine ⟨?_,by simp [Answer.newRelease,h]⟩
  rw [x.2.1,(original_iff ..).1] at h
  rw [y.2.1,(original_iff ..).1]
  exact ⟨h.1.imp_right (fun g => ⟨g.1,pay g.2⟩),
    h.2.imp (fun g => y.1.2.2.2.2.1.mpr (x.1.2.2.2.2.1.mp g)) pay⟩

end Dogma.Redress.Release.Later
