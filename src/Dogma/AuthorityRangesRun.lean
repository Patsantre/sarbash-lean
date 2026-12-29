import Dogma.AuthorityRanges




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Ranges
open Company.Hold (Step)
open Redress.Delay (lateDebt debtor_iff openAt Part)



def outcome (r : Reading) (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap)
    (n : Nat) (sig : Bool) (t : Moment) : Finding :=
  let g := focus r f n
  ⟨credit f x t sig, Scope.actions .whole g x n sig t, some (Scope.lag .whole b g x gs n sig t)⟩

def eligible (r : Reading) (f : File) (x : Item Delivery) (n : Nat) (sig : Bool) (t : Moment) :=
  matchAt f x t && compatible f n t && f.p.authenticSignature.allows sig && complete r f t

def analyze (r b f x gs n sig t) :=
  if eligible r f x n sig t then some (outcome r b f x gs n sig t) else none

def timeline (r b) (f : File) (x gs) (qs : List (Nat × Moment)) :=
  f.p.authenticSignature.options.map fun sig =>
    (sig, qs.map fun q => analyze r b f x gs q.1 sig q.2)

theorem legacyAt (v b f x gs n sig t) :
    analyze (legacy v) b f x gs n sig t = Scope.analyze v b f x gs n sig t := by
  unfold analyze eligible outcome Scope.analyze
  rw [legacyComplete,legacyFocus]
  cases v <;> rfl

theorem legacyTimeline (v b f x gs qs) :
    timeline (legacy v) b f x gs qs = Scope.timeline v b f x gs qs := by
  simp only [timeline,Scope.timeline,legacyAt]

theorem Same.atUnit {r s} (h : Same r s) (b f x gs n sig t) :
    analyze r b f x gs n sig t = analyze s b f x gs n sig t := by
  simp only [analyze,eligible,outcome,h.check,h.filtered]

theorem Same.timelineEq {r s} (h : Same r s) (b f x gs qs) :
    timeline r b f x gs qs = timeline s b f x gs qs := by
  simp only [timeline,h.atUnit]


def Applicable (r f x n sig t) :=
  Suitable f x t ∧ Fits f n t ∧ f.p.authenticSignature.allows sig = true ∧ Complete r f t

def MayWait (r f x n sig t) :=
  (credit f x t sig).credited ≤ n ∧ Entitled r f n t

def Delayed (r b f x gs n sig t) :=
  Overdue (posted f x t sig).calendar n t ∧ ¬(Entitled r f n t ∧ (b = true → Ready f gs t))

def Answer (r b f x gs n sig t) (y : Finding) :=
  y.money = credit f x t sig ∧
  ((MayWait r f x n sig t ∧ y.steps = [.defer,.ask .fromPrincipal,.ask .sealed]) ∨
   (¬MayWait r f x n sig t ∧ y.steps = [])) ∧
  ∃ z, y.delay = some z ∧ (z = true ↔ Delayed r b f x gs n sig t)

theorem eligible_iff (r f x n sig t) : eligible r f x n sig t = true ↔ Applicable r f x n sig t := by
  simp [eligible,Applicable,matchAt_iff,compatible_iff,complete_iff,and_assoc]

theorem menuOnUnit (r f x n sig t) (fit : Fits f n t) :
    Scope.actions .whole (focus r f n) x n sig t =
      if decide ((credit f x t sig).credited ≤ n) && canDefer (focus r f n) t
      then [Step.defer,.ask .fromPrincipal,.ask .sealed] else [] := by
  have h : openAt (posted f x t sig).calendar n t = decide ((credit f x t sig).credited ≤ n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [residual,fit.2.1,and_true,decide_eq_true_eq]
  change (if openAt (posted (focus r f n) x t sig).calendar n t
          then menu (focus r f n) t else []) = _
  have eq : (posted (focus r f n) x t sig).calendar = (posted f x t sig).calendar := by
    cases r <;> rfl
  rw [eq,h]
  unfold menu
  cases decide ((credit f x t sig).credited ≤ n) <;> simp

theorem lag_iff (r b f x gs n sig t) :
    Scope.lag .whole b (focus r f n) x gs n sig t = true ↔ Delayed r b f x gs n sig t := by
  have h : lateDebt (posted f x t sig).calendar n t = true ↔
      Overdue (posted f x t sig).calendar n t := debtor_iff ..
  have eq : Scope.lag .whole b (focus r f n) x gs n sig t =
      (lateDebt (posted f x t sig).calendar n t &&
       !(canDefer (focus r f n) t && (!b || ready f gs t))) := by cases r <;> rfl
  rw [eq,Delayed,←h,←right_iff,←canDefer_iff,←ready_iff]
  cases lateDebt (posted f x t sig).calendar n t <;> cases canDefer (focus r f n) t <;>
    cases b <;> cases ready f gs t <;> decide

theorem outcome_iff (r b f x gs n sig t y) (fit : Fits f n t) :
    outcome r b f x gs n sig t = y ↔ Answer r b f x gs n sig t y := by
  have wait : (decide ((credit f x t sig).credited ≤ n) && canDefer (focus r f n) t) = true ↔
      MayWait r f x n sig t := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,canDefer_iff,right_iff,MayWait]
  cases y with
  | mk money steps delay =>
    rw [eq_comm]
    simp only [outcome,Answer,menuOnUnit _ _ _ _ _ _ fit,←wait,←lag_iff]
    cases decide ((credit f x t sig).credited ≤ n) && canDefer (focus r f n) t <;>
      cases delay <;> simp [←Bool.eq_iff_iff]

theorem analyze_iff (r b f x gs n sig t y) :
    analyze r b f x gs n sig t = some y ↔
      Applicable r f x n sig t ∧ Answer r b f x gs n sig t y := by
  unfold analyze
  split
  · rename_i h
    have ok := (eligible_iff ..).mp h
    simp only [Option.some.injEq,ok,true_and,outcome_iff _ _ _ _ _ _ _ _ _ ok.2.1]
  · rename_i h
    simp [←eligible_iff,h]

theorem missing_iff (r b f x gs n sig t) :
    analyze r b f x gs n sig t = none ↔ ¬Applicable r f x n sig t := by
  rw [←eligible_iff]
  cases h : eligible r f x n sig t <;> simp [analyze,h]


def History (r : Reading) (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap) (sig : Bool) :
    List (Nat × Moment) → List (Option Finding) → Prop
  | [], [] => True
  | (n,t)::qs, none::ys => ¬Applicable r f x n sig t ∧ History r b f x gs sig qs ys
  | (n,t)::qs, some y::ys => (Applicable r f x n sig t ∧ Answer r b f x gs n sig t y) ∧
      History r b f x gs sig qs ys
  | _, _ => False

theorem timeline_iff (r b f x gs qs sig ys) :
    (sig,ys) ∈ timeline r b f x gs qs ↔
      f.p.authenticSignature.allows sig = true ∧ History r b f x gs sig qs ys := by
  have aligned : qs.map (fun q => analyze r b f x gs q.1 sig q.2) = ys ↔
      History r b f x gs sig qs ys := by
    induction qs generalizing ys with
    | nil => cases ys <;> simp [History]
    | cons q qs ih =>
      cases q
      cases ys with
      | nil => simp [History]
      | cons y ys => cases y <;> simp only [History,List.map_cons,List.cons.injEq,ih,
                                          analyze_iff,missing_iff]
  rw [←aligned]
  simp only [timeline,List.mem_map,Evidence.option_iff,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,a,rfl,q⟩; exact ⟨a,q⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

theorem steps_iff (r b f x gs n sig t y) (s : Step)
    (h : analyze r b f x gs n sig t = some y) :
    s ∈ y.steps ↔ MayWait r f x n sig t ∧
      (s = .defer ∨ s = .ask .fromPrincipal ∨ s = .ask .sealed) := by
  rcases ((analyze_iff ..).mp h).2.2.1 with ⟨a,v⟩|⟨a,v⟩ <;> simp [v,a]

theorem fromInput (r b f x gs n sig t) (s : Step) :
    (∃ y, (sig,[some y]) ∈ timeline r b f x gs [(n,t)] ∧ s ∈ y.steps) ↔
    Applicable r f x n sig t ∧ MayWait r f x n sig t ∧
      (s = .defer ∨ s = .ask .fromPrincipal ∨ s = .ask .sealed) := by
  simp only [timeline_iff,History,and_true,←analyze_iff]
  constructor
  · rintro ⟨y,⟨_,obs⟩,step⟩
    exact ⟨((analyze_iff ..).mp obs).1,(steps_iff _ _ _ _ _ _ _ _ _ _ obs).mp step⟩
  · rintro ⟨a,k⟩
    have obs : analyze r b f x gs n sig t = some (outcome r b f x gs n sig t) := by
      simp [analyze,(eligible_iff ..).mpr a]
    exact ⟨_,⟨a.2.2.1,obs⟩,(steps_iff _ _ _ _ _ _ _ _ _ _ obs).mpr k⟩



theorem waiting_iff (r b f x gs n sig t y) (obs : analyze r b f x gs n sig t = some y)
    (lo : (credit f x t sig).credited ≤ n) (law : f.p.lawException = false)
    (direct : f.p.handedByPrincipal = false) (named : f.p.named ∉ f.p.agreementNames) :
    Step.defer ∈ y.steps ↔ ¬Confirmed r f n t := by
  have ok := ((analyze_iff ..).mp obs).1
  have doc := ok.1.1
  have face : Face f t := by
    rcases ok.2.1.2.2 with g|g
    · exact g.2.1
    · simp [doc] at g
  rw [steps_iff _ _ _ _ _ _ _ _ _ _ obs]
  simp [MayWait,Entitled,lo,doc,face,law,direct,named]

theorem untilReply (r b f x gs n sig t y u) (obs : analyze r b f x gs n sig t = some y)
    (lo : (credit f x t sig).credited ≤ n) (law : f.p.lawException = false)
    (direct : f.p.handedByPrincipal = false) (named : f.p.named ∉ f.p.agreementNames)
    (first : First (focus r f n) u) :
    Step.defer ∈ y.steps ↔ t.earlier u = true := by
  rw [waiting_iff _ _ _ _ _ _ _ _ _ obs lo law direct named,since _ _ _ _ _ first,
      Moment.through_iff,Moment.before_iff]
  omega

theorem delay_iff (r b f x gs n sig t y) (h : analyze r b f x gs n sig t = some y) :
    y.delay = some true ↔ Delayed r b f x gs n sig t := by
  obtain ⟨z,eq,d⟩ := ((analyze_iff ..).mp h).2.2.2
  rw [eq,Option.some.injEq,d]

theorem protected_iff (r b f x gs n sig t y) (h : analyze r b f x gs n sig t = some y)
    (due : Overdue (posted f x t sig).calendar n t) :
    y.delay = some false ↔ Step.defer ∈ y.steps ∧ (b = true → Ready f gs t) := by
  obtain ⟨z,eq,d⟩ := ((analyze_iff ..).mp h).2.2.2
  have openUnit := ((residual ..).mp due.1).1
  simp only [Delayed,due,true_and] at d
  rw [eq,steps_iff _ _ _ _ _ _ _ _ _ _ h]
  simp only [MayWait,openUnit,true_and,true_or,and_true,Option.some.injEq]
  cases z <;> simp at d ⊢ <;> exact d

theorem shield (r b f x gs n sig t y) (obs : analyze r b f x gs n sig t = some y)
    (wait : Step.defer ∈ y.steps) (can : b = true → Ready f gs t) : y.delay = some false := by
  obtain ⟨z,eq,d⟩ := ((analyze_iff ..).mp obs).2.2.2
  have right := ((steps_iff _ _ _ _ _ _ _ _ _ _ obs).mp wait).1.2
  exact eq.trans (congrArg some (Bool.eq_false_iff.mpr fun e => (d.mp e).2 ⟨right,can⟩))

theorem sameAccount (r b f x gs n m sig t y z)
    (u : analyze r b f x gs n sig t = some y) (v : analyze r b f x gs m sig t = some z) :
    y.money = z.money :=
  ((analyze_iff ..).mp u).2.1.trans ((analyze_iff ..).mp v).2.1.symm

theorem payment (r b f x gs n sig t y) (obs : analyze r b f x gs n sig t = some y)
    (seen : x.time.through t = true) :
    Recipient.routed .author (Company.file f.p (authority f x sig)) x [] t = some y.money ∧
    Balances f.p.bond.units (if authority f x sig then x.what.units else 0) y.money := by
  obtain ⟨ok,m,_⟩ := (analyze_iff ..).mp obs
  rw [m]
  exact ⟨routed f x t sig ok.1 seen,(settle_iff ..).mp (by simp [credit,seen])⟩




def inventory (r f x sig t) :=
  if eligible r f x 0 sig t then
    some ((throughZero f.calendar.debt.units).filter fun n =>
      openAt (posted f x t sig).calendar n t && received (focus r f n) t)
  else none

theorem inventory_iff (r f x sig t ns) (h : inventory r f x sig t = some ns) (n) :
    n ∈ ns ↔ (credit f x t sig).credited ≤ n ∧ n < f.calendar.debt.units ∧ Confirmed r f n t := by
  unfold inventory at h
  split at h <;> try contradiction
  cases Option.some.inj h
  simp only [List.mem_filter,throughZero_iff,Bool.and_eq_true,residual,confirmed_iff]
  exact ⟨fun ⟨_,⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨Nat.le_of_lt b,⟨a,b⟩,c⟩⟩


theorem inventoryWait (r b f x gs n sig t y ns)
    (obs : analyze r b f x gs n sig t = some y) (list : inventory r f x sig t = some ns)
    (lo : (credit f x t sig).credited ≤ n) (law : f.p.lawException = false)
    (direct : f.p.handedByPrincipal = false) (named : f.p.named ∉ f.p.agreementNames) :
    Step.defer ∈ y.steps ↔ n ∉ ns := by
  rw [waiting_iff _ _ _ _ _ _ _ _ _ obs lo law direct named]
  have hi := ((analyze_iff ..).mp obs).1.2.1.2.1
  simp [inventory_iff _ _ _ _ _ _ list,lo,hi]

theorem once (r f x sig t ns) (h : inventory r f x sig t = some ns) :
    EventKeys.Unique ns := by
  have distinct (p : Nat → Bool) (m : Nat) : EventKeys.Unique ((throughZero m).filter p) := by
    induction m with
    | zero =>
      cases z : p 0 <;> simp [throughZero,z] <;> constructor
      · simp
      · constructor
    | succ m ih =>
      rw [throughZero,List.filter_cons]
      split
      · refine .add (fun h => ?_) ih
        have v := (throughZero_iff ..).mp (List.mem_filter.mp h).1
        omega
      · exact ih
  unfold inventory at h
  split at h <;> try contradiction
  cases Option.some.inj h
  exact distinct _ _

theorem Same.inventoryEq {r s} (h : Same r s) (f x sig t) :
    inventory r f x sig t = inventory s f x sig t := by
  simp only [inventory,eligible,h.check,h.filtered]


def entire (r : Reading) (f : File) (x : Item Delivery) (sig : Bool) (t : Moment) (p : Part) : Option Bool := do
  let ns ← inventory r f x sig t
  if p.fits f.calendar.debt.units then some (p.members.all fun i => decide (i ∈ ns))
  else none

theorem entire_iff (r f x sig t p) :
    entire r f x sig t p = some true ↔
      Applicable r f x 0 sig t ∧ p.lo < p.hi ∧ p.hi ≤ f.calendar.debt.units ∧
      ∀ i, p.lo ≤ i → i < p.hi → (credit f x t sig).credited ≤ i ∧ Confirmed r f i t := by
  cases h : inventory r f x sig t with
  | none =>
    have k : ¬Applicable r f x 0 sig t := by
      intro a
      simp [inventory,(eligible_iff ..).mpr a] at h
    simp [entire,h,k]
  | some ns =>
    have a : Applicable r f x 0 sig t := by
      unfold inventory at h
      split at h
      · exact (eligible_iff ..).mp (by assumption)
      · contradiction
    simp [entire,h,a,Part.fits,List.all_eq_true,Redress.Delay.part,
          inventory_iff _ _ _ _ _ ns h,and_assoc]
    intro _ hi
    constructor
    · intro u i l g
      exact ⟨(u i l g).1,(u i l g).2.2⟩
    · intro u i l g
      exact ⟨(u i l g).1,Nat.lt_of_lt_of_le g hi,(u i l g).2⟩

end Dogma.Verification.CitizenWait.Share.Ranges
