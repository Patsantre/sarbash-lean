import Dogma.FaultGround





set_option autoImplicit false
namespace Dogma.Redress.Fault.Chance

abbrev Ledger := List (Item Delivery)
structure Case where
  facts : File
  due : Moment
  loss : Loss
  journal : Ledger




def initial (x : Case) : File :=
  {x.facts with breach:={x.facts.breach with event:=x.due}}

theorem sameDebt (x : Case) (t : Moment) (h : x.due.earlier x.facts.breach.event=true)
    (m : Interest x.facts.breach t x.loss) :
    Interest (initial x).breach t x.loss ∧
      newDuty (initial x).breach x.loss=newDuty x.facts.breach x.loss := by
  obtain ⟨k,a,q⟩ := m
  refine ⟨⟨k,?_,q⟩,rfl⟩
  change x.loss.atTime.inside x.due t=true
  simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at h a ⊢
  exact ⟨by omega,a.2⟩

def knownEntries (x : Case) (t : Moment) :=
  x.journal.filter fun e => e.time.through t

def directed (i : Incident) (l : Loss) (e : Item Delivery) :=
  (i.event.earlier e.time && i.debt.direct e) ||
  (l.atTime.earlier e.time && (newDuty i l).direct e)




def observedInTime (x : Case) :=
  let a := x.facts
  let d := a.breach.event
  a.close.all (d.through ·) && a.grade.all (fun p => d.through p.1) &&
  (a.wrongful.fact==Evidence.unknown || d.through a.wrongful.atTime)

def Discovery (x : Case) :=
  let a := x.facts
  let d := a.breach.event
  (∀ t,a.close=some t → d.through t=true) ∧
  (∀ p,a.grade=some p → d.through p.1=true) ∧
  (a.wrongful.fact=.unknown ∨ d.through a.wrongful.atTime=true)

theorem chronology (x) : observedInTime x=true ↔ Discovery x := by
  cases h : x.facts.close <;> cases g : x.facts.grade <;>
    simp [observedInTime,Discovery,h,g,Option.all,and_assoc]

def move (x : Case) (t : Moment) :=
  let i := x.facts.breach
  let b := i.debt
  let ys := knownEntries x t
  i.kind==Breach.missing && b.conduct==Mode.doAct && b.object==Object.money x.loss.currency &&
  decide (0<b.units) && b.debtor != b.creditor && x.due.earlier i.event &&
  relevant i t x.loss && x.loss.id != b.key &&
  observedInTime x && Trace.ordered ys && ys.all (directed i x.loss)

def Fits (x : Case) (t : Moment) :=
  let i := x.facts.breach
  let b := i.debt
  i.kind=Breach.missing ∧ b.conduct=Mode.doAct ∧ b.object=Object.money x.loss.currency ∧
  0<b.units ∧ b.debtor≠b.creditor ∧ x.due.earlier i.event=true ∧
  Interest i t x.loss ∧ x.loss.id≠b.key ∧ Discovery x ∧ Trace.Admissible (knownEntries x t) ∧
  ∀ e∈x.journal,e.time.through t=true →
    (i.event.earlier e.time=true ∧ Qualifies b e) ∨
    (x.loss.atTime.earlier e.time=true ∧ Qualifies (newDuty i x.loss) e)

theorem line (x t) : move x t=true ↔ Fits x t := by
  simp [move,Fits,directed,knownEntries,List.all_eq_true,List.mem_filter,direct_iff,
    relevant_iff,chronology,Trace.ordered_iff,and_assoc]

theorem separate (x t) (h : Fits x t) (e) :
    ¬(Qualifies x.facts.breach.debt e ∧ Qualifies (newDuty x.facts.breach x.loss) e) := by
  intro k
  exact h.2.2.2.2.2.2.2.1 (k.2.2.1.symm.trans k.1.2.1)

structure Report where
  decision : Result
  loan : Account
  harm : Account
  claim : Option Nat
  deriving Repr,DecidableEq

def principal (x : Case) (t : Moment) :=
  balance x.facts.breach.debt t (knownEntries x t)
def fact (x : Case) (t : Moment) :=
  balance (newDuty x.facts.breach x.loss) t (knownEntries x t)

def review (u v) (x : Case) (t : Moment) :=
  if move x t then
    some (Report.mk (resolve u v (initial x) t) (principal x t) (fact x t)
      ((award u v (initial x) t x.loss).map (fun _ => (fact x t).openAmount)))
  else none

theorem state (u v x t r) : review u v x t=some r ↔
    Fits x t ∧ r.decision=resolve u v (initial x) t ∧
      r.loan=principal x t ∧ r.harm=fact x t ∧
      r.claim=if liable r.decision=.yes then some r.harm.openAmount else none := by
  cases r with
  | mk k m n a =>
    cases e : move x t with
    | false => simp [review,←line,e]
    | true =>
      have h := (line ..).mp e
      have z := (cause (initial x).breach t x.loss true (newDuty (initial x).breach x.loss)).mpr
        ⟨(sameDebt x t h.2.2.2.2.2.1 h.2.2.2.2.2.2.1).1,rfl,h.2.2.2.2.2.2.2.1,rfl⟩
      simp only [review,e,if_true,Option.some.injEq,Report.mk.injEq,h,true_and,award,z]
      constructor
      · rintro ⟨rfl,rfl,rfl,rfl⟩
        cases liable (resolve u v (initial x) t) <;> simp [z]
      rintro ⟨rfl,rfl,rfl,rfl⟩
      cases liable (resolve u v (initial x) t) <;> simp [z]

theorem consistent (u v x t r) (h : review u v x t=some r) :
    Discovery x ∧ x.facts.breach.event.through t=true := by
  obtain ⟨a,_⟩ := (state ..).mp h
  have p := a.2.2.2.2.2.2.1.2.1
  refine ⟨a.2.2.2.2.2.2.2.2.1,?_⟩
  simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff] at p ⊢
  omega

theorem accounts (u v x t r) (h : review u v x t=some r) :
    (∃ n,Received x.facts.breach.debt t (knownEntries x t) n ∧
        Balances x.facts.breach.debt.units n r.loan) ∧
    (∃ n,Received (newDuty x.facts.breach x.loss) t (knownEntries x t) n ∧
        Balances x.loss.units n r.harm) := by
  obtain ⟨_,_,p,l,_⟩ := (state ..).mp h
  exact ⟨(balance_iff ..).mp p.symm,(balance_iff ..).mp l.symm⟩

theorem innocent (u v x t r) (h : review u v x t=some r)
    (ok : Ground.Record v (initial x) t)
    (careful : Ground.effort (initial x) t=.yes)
    (grade : Ground.observed (initial x) t=none)
    (ordinary : standard u (initial x).facts (initial x).breach.event=.fault) :
    r.claim=none := by
  obtain ⟨_,d,_,_,c⟩ := (state ..).mp h
  rw [d,Ground.result _ _ _ _ ok,ordinary,careful,grade] at c
  rw [c]
  cases Ground.prevented v (initial x) t <;> rfl

theorem risk (u v x t r) (h : review u v x t=some r)
    (ok : Ground.Record v (initial x) t)
    (careful : Ground.effort (initial x) t=.yes)
    (grade : Ground.observed (initial x) t=none)
    (special : standard u (initial x).facts (initial x).breach.event=.risk)
    (endOfReview : locked (initial x).close t=true) :
    r.claim=some r.harm.openAmount ↔
      ¬∃ e∈(initial x).events,force v (initial x).breach (record (initial x).close t) e=true := by
  obtain ⟨_,d,_,_,c⟩ := (state ..).mp h
  rw [c,d,← Ground.trade u v (initial x) t ok special (by rw [careful];decide)
    (fun _ => grade) endOfReview]
  split <;> simp_all

end Dogma.Redress.Fault.Chance
