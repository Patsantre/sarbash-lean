import Dogma.TheftReasonFrame



set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft.Reason
open Redress.Delay
open Redress.Fault (Finding)



structure Papers where
  first : Redress.Incident
  event : Loss
  harm : Redress.Loss
  accidental : Finding
  presence : Finding
  fromDelay : Finding
  fromTheft : Finding
  sameIfTimely : Finding
  deriving Repr, DecidableEq

def seen (since cut : Moment) (f : Finding) :=
  if since.through f.atTime then Redress.Fault.visible f cut else Evidence.unknown

theorem proved (a t f) : seen a t f = .yes ↔
    a.through f.atTime = true ∧ f.atTime.through t = true ∧ f.fact = .yes := by
  cases h : a.through f.atTime <;> cases k : f.atTime.through t <;>
    simp [seen,Redress.Fault.visible,h,k]


def accepts (x : Case) (p : Papers) :=
  frame x && p.first == x.failure.breach && p.event == x.theft &&
    p.harm == x.price.damage && seen x.theft.when x.atCut p.accidental == .yes

theorem accepts_iff (x p) : accepts x p = true ↔
    frame x = true ∧ p.first = x.failure.breach ∧ p.event = x.theft ∧
    p.harm = x.price.damage ∧ x.theft.when.through p.accidental.atTime = true ∧
    p.accidental.atTime.through x.atCut = true ∧ p.accidental.fact = .yes := by
  simp [accepts,proved,and_assoc]




inductive ProofMode where | possible | established deriving DecidableEq, Repr
inductive Defence where | without | difference deriving DecidableEq, Repr

def weight (m : ProofMode) (e : Evidence) : Evidence :=
  match m, e with
  | .established, .unknown => .no
  | _, v => v

def support (m : ProofMode) (x : Case) (f : Finding) :=
  weight m (seen x.price.damage.atTime x.atCut f)

theorem supported (x f) :
    (support .established x f).allows true = true ↔
    x.price.damage.atTime.through f.atTime = true ∧
    f.atTime.through x.atCut = true ∧ f.fact = .yes := by
  rw [← proved]
  unfold support
  cases seen x.price.damage.atTime x.atCut f <;> decide

structure Choice where
  responsible : Bool
  harm : Bool
  first : Bool
  second : Bool
  same : Bool
  deriving DecidableEq, Repr

def choices (m : ProofMode) (x : Case) (p : Papers) :=
  if accepts x p then
    (initialAnswer x).options.bind fun a =>
    (support m x p.presence).options.bind fun h =>
    (support m x p.fromDelay).options.bind fun d =>
    (support m x p.fromTheft).options.bind fun e =>
    (support m x p.sameIfTimely).options.map fun s => Choice.mk a h d e s
  else []

def Compatible (m : ProofMode) (x : Case) (p : Papers) (w : Choice) : Prop :=
  accepts x p = true ∧ (initialAnswer x).allows w.responsible = true ∧
  (support m x p.presence).allows w.harm = true ∧
  (support m x p.fromDelay).allows w.first = true ∧
  (support m x p.fromTheft).allows w.second = true ∧
  (support m x p.sameIfTimely).allows w.same = true

theorem choices_iff (m x p w) : w ∈ choices m x p ↔ Compatible m x p w := by
  cases a : accepts x p with
  | false => simp [choices,Compatible,a]
  | true =>
    obtain ⟨u,v,i,j,k⟩ := w
    simp only [choices,Compatible,a,if_true,true_and,Joint.collect,
      List.mem_map,Evidence.option_iff,Choice.mk.injEq]
    constructor
    · rintro ⟨_,b,_,c,_,d,_,e,_,f,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨b,c,d,e,f⟩
    · rintro ⟨b,c,d,e,f⟩
      exact ⟨u,b,v,c,i,d,j,e,k,f,rfl,rfl,rfl,rfl,rfl⟩


structure Decision where
  missed : Bool
  responsible : Bool
  storage : Redress.Fault.Result
  risk : Bool
  fate : Fate
  byDelay : Bool
  byTheft : Bool
  duty : Option Bond
  total : Nat
  deriving DecidableEq, Repr

def shifts (x : Case) (u : Onset) (a : Bool) :=
  exposed x .late && (u == .late || a)

def decideOne (r : Reading) (u : Onset) (v : Defence) (x : Case) (w : Choice) : Decision :=
  let took := shifts x u w.responsible
  let net := w.harm && !(v == .difference && w.same)
  let d := w.responsible && x.price.damage.linked && w.first && net
  let e := took && x.theftCaused && w.second && net
  ⟨start x,w.responsible,localFault x.holder x.atCut,took,settleLoss r ⟨took,false,false⟩,
    d,e,awardIf x (d || e),overlapCost d e x.price.damage.units⟩

def answers (r : Reading) (u : Onset) (v : Defence) (m : ProofMode) (x : Case) (p : Papers) :=
  (choices m x p).map (decideOne r u v x)



def During (x : Case) : Prop :=
  x.calendar.due.earlier x.theft.when = true ∧
  (∀ t, (Edge.mark x.calendar.due true).through t = true →
    t.earlier (Edge.mark x.theft.when) = true →
    lateDebt (Edge.entries x.calendar) 0 t = true) ∧
  paused x.calendar 0 x.theft.when = false

theorem shifts_iff (x u a) : shifts x u a = true ↔ During x ∧ (u = .late ∨ a = true) := by
  simp [shifts,exposed,shiftsHere,across,During,and_assoc]

def Difference (v : Defence) (w : Choice) :=
  w.harm = true ∧ (v = .without ∨ w.same = false)

def Permitted (r : Reading) (u : Onset) (v : Defence) (x : Case) (w : Choice)
    (z : Decision) : Prop :=
  z.missed = start x ∧ z.responsible = w.responsible ∧ z.storage = .diligent ∧
  (z.risk = true ↔ During x ∧ (u = .late ∨ w.responsible = true)) ∧
  z.fate = settleLoss r ⟨z.risk,false,false⟩ ∧
  (z.byDelay = true ↔ w.responsible = true ∧ x.price.damage.linked = true ∧
     w.first = true ∧ Difference v w) ∧
  (z.byTheft = true ↔ z.risk = true ∧ x.theftCaused = true ∧
     w.second = true ∧ Difference v w) ∧
  z.duty = (if z.byDelay || z.byTheft then some (bill x) else none) ∧
  z.total = (if z.byDelay || z.byTheft then x.price.damage.units else 0)

theorem decision_iff (r u v x w z) (f : frame x = true) :
    decideOne r u v x w = z ↔ Permitted r u v x w z := by
  have n : (w.harm && !(v == Defence.difference && w.same)) = true ↔ Difference v w := by
    cases v <;> simp [Difference]
  rw [Permitted,← shifts_iff,← n]
  simp only [← Bool.and_eq_true,← Bool.eq_iff_iff,← Bool.and_assoc]
  cases z
  simp only [decideOne,awardIf,overlapCost,diligent _ f,Decision.mk.injEq,← Bool.and_assoc]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h,k⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.symm,k.symm⟩

theorem answers_iff (r u v m x p z) :
    z ∈ answers r u v m x p ↔ ∃ w, Compatible m x p w ∧ Permitted r u v x w z := by
  simp only [answers,List.mem_map,choices_iff]
  exact exists_congr fun w => and_congr_right fun h =>
    decision_iff _ _ _ _ _ _ ((accepts_iff ..).mp h.1).1

def question (r u v m x p) (ask : Decision → Bool) :=
  Evidence.conclude (answers r u v m x p) ask

theorem certain_iff (r u v m x p ask) :
    question r u v m x p ask = .yes ↔
    (∃ z, ∃ w, Compatible m x p w ∧ Permitted r u v x w z) ∧
    ∀ z, (∃ w, Compatible m x p w ∧ Permitted r u v x w z) → ask z = true := by
  simp only [question,Evidence.certain_iff,answers_iff]



theorem oneLoss (r u v m x p z) (h : z ∈ answers r u v m x p) :
    (z.duty = some (bill x) ↔ z.byDelay = true ∨ z.byTheft = true) ∧
    (z.total = x.price.damage.units ↔ z.byDelay = true ∨ z.byTheft = true) ∧
    (z.total = 0 ↔ z.byDelay = false ∧ z.byTheft = false) ∧
    z.total = (z.duty.map Bond.units).getD 0 := by
  obtain ⟨w,c,_,_,_,_,_,_,_,b,t⟩ := (answers_iff ..).mp h
  have pos := Nat.ne_of_gt (amountPositive _ ((accepts_iff ..).mp c.1).1)
  rw [b,t]
  cases z.byDelay <;> cases z.byTheft <;>
    simp [bill,Redress.newDuty,pos,Ne.symm pos]

theorem prevented (r u v m x p z) (h : z ∈ answers r u v m x p)
    (o : prevents x.calendar 0 x.theft.when = true) :
    z.risk = false ∧ z.byTheft = false := by
  obtain ⟨_,c,_,_,_,risk,_,_,claim,_⟩ := (answers_iff ..).mp h
  have f := ((accepts_iff ..).mp c.1).1
  have alive : openAt x.calendar 0 x.theft.when = true := by
    simp only [frame,Bool.and_eq_true] at f
    exact f.1.1.1.2
  have no : z.risk = false := by
    rw [← Bool.not_eq_true,risk]
    rintro ⟨⟨l,_,b⟩,_⟩
    have e := (excludes _ _ _ o).1
    simp [lateDebt,late,alive,l,b] at e
  exact ⟨no,by simp [← Bool.not_eq_true,claim,no]⟩



theorem sameHarm (r u m x p z) (h : z ∈ answers r u .difference m x p)
    (a : seen x.price.damage.atTime x.atCut p.sameIfTimely = .yes) :
    z.byDelay = false ∧ z.byTheft = false ∧ z.duty = none ∧ z.total = 0 := by
  obtain ⟨w,c,_,_,_,_,_,d,e,b,t⟩ := (answers_iff ..).mp h
  have s := c.2.2.2.2.2
  have same : w.same = true := by
    cases m <;> simpa [support,a,weight,Evidence.allows] using s
  have no : ¬Difference .difference w := by simp [Difference,same]
  have first : z.byDelay = false := by rw [← Bool.not_eq_true,d]; simp [no]
  have last : z.byTheft = false := by rw [← Bool.not_eq_true,e]; simp [no]
  simp [b,t,first,last]

def Proven (x : Case) (f : Finding) :=
  x.price.damage.atTime.through f.atTime = true ∧
    f.atTime.through x.atCut = true ∧ f.fact = .yes

theorem recordValue (x f b) (h : (support .established x f).allows b = true) :
    b = true ↔ Proven x f := by
  rw [Proven,← supported]
  cases b <;> unfold support at * <;> cases q : seen x.price.damage.atTime x.atCut f <;>
    simp [q,weight,Evidence.allows] at h ⊢

theorem proofOfCauses (r u v x p z) (h : z ∈ answers r u v .established x p) :
    let net := Proven x p.presence ∧ (v = .without ∨ ¬Proven x p.sameIfTimely)
    (z.byDelay = true ↔ z.responsible = true ∧ x.price.damage.linked = true ∧
      Proven x p.fromDelay ∧ net) ∧
    (z.byTheft = true ↔ z.risk = true ∧ x.theftCaused = true ∧
      Proven x p.fromTheft ∧ net) := by
  obtain ⟨w,⟨_,_,a,b,c,d⟩,_,s,_,_,_,f,g,_⟩ := (answers_iff ..).mp h
  simp only [f,g,s,Difference,← recordValue _ _ _ a,← recordValue _ _ _ b,
    ← recordValue _ _ _ c,← recordValue _ _ _ d,Bool.not_eq_true,and_self]



def capped (k : Option Nat) (t : Treatment) (z : Decision) :=
  exposure (if z.byTheft then t else .followsLiability) k z.total

theorem classification (k z) :
    capped (some k) .separateRisk z ≠ capped (some k) .followsLiability z ↔
    z.byTheft = true ∧ k < z.total := by
  cases b : z.byTheft <;> simp [capped,b,Redress.Delay.distinct]

end Dogma.Impediment.Delay.Theft.Reason
