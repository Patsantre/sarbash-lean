import Dogma.CessionForward
import Dogma.CessionWithoutLetter
import Dogma.Lodging




set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk
open Mail
open Bank (Placement)

structure Post where
  inventory : Evidence
  letters : List Letter
  papers : List Paper := []
  deriving DecidableEq, Repr

def Post.box (f : Post) : Box := ⟨.writing, f.letters, f.papers⟩


def Prior (m : Move) (t : Moment) (f : Post) :=
  ∃ l ∈ f.letters, Concerns .writing m l ∧
    ∃ d, l.reached = some d ∧ l.sent.through d = true ∧ d.earlier t = true

def SilentAt (m : Move) (t : Moment) (f : Post) :=
  ∀ l ∈ f.letters, ¬ Effective .writing m t l

theorem silent_iff (m t f) : SilentAt m t f ↔ seen f.box t m = false := by
  rw [Bool.eq_false_iff, Ne, notified]
  simp [SilentAt, Post.box]

theorem prior_iff (m t f) : Prior m t f ↔ priorDelivery f.box t m = true :=
  (Fiction.prior_iff f.box t m).symm

def Settled (m : Move) (t : Moment) (f : Post) :=
  f.inventory = .yes ∧ ConsistentDates f.box m t ∧
    (SilentAt m t f ∨ Prior m t f)

def complete (m : Move) (t : Moment) (f : Post) :=
  f.inventory == .yes && sequenceOK f.box m t && !undecided f.box t m

theorem complete_iff (m t f) : complete m t f = true ↔ Settled m t f := by
  simp only [Settled, complete, Bool.and_eq_true, beq_iff_eq, sequence_iff, silent_iff,
    prior_iff, undecided]
  cases seen f.box t m <;> cases priorDelivery f.box t m <;> simp [and_assoc]




structure Position where
  bearer : Option Person
  canWithhold : Bool
  onLetter : Option Demand.Report
  deriving Repr, DecidableEq

def position (m : Move) (t : Moment) (f : Post) : Position :=
  let got := seen f.box t m
  ⟨if got then none else some m.next, !clear f.box t m,
   if got then some (Demand.decideAt f.box t m) else none⟩

def Ready (x : Placement) (t : Moment) :=
  (∃ s, Bank.place x x.m.date = some s) ∧ x.m.date.earlier t = true

def inspect (x : Placement) (t : Moment) (f : Post) : Option Position := do
  let _ ← Bank.place x x.m.date
  guard (x.m.date.earlier t && complete x.m t f)
  return position x.m t f

theorem inspect_iff (x t f z) : inspect x t f = some z ↔
    Ready x t ∧ Settled x.m t f ∧ position x.m t f = z := by
  cases h : Bank.place x x.m.date <;>
    simp [inspect, Ready, h, guard, complete_iff, and_assoc]

theorem risk_iff {x t f z} (ok : inspect x t f = some z) (p : Person) :
    z.bearer = some p ↔ p = x.m.next ∧ SilentAt x.m t f := by
  obtain ⟨_, _, rfl⟩ := (inspect_iff ..).mp ok
  rw [silent_iff]
  cases h : seen f.box t x.m <;> simp [position, h, eq_comm]

theorem removed_iff {x t f z} (ok : inspect x t f = some z) :
    z.bearer = none ↔ Prior x.m t f := by
  obtain ⟨_, ⟨_, _, h⟩, rfl⟩ := (inspect_iff ..).mp ok
  rw [prior_iff]
  rw [silent_iff, prior_iff] at h
  constructor
  · intro k
    exact h.resolve_left (fun u => by simp [position,u] at k)
  · intro k
    have y := Fiction.noticed (b:=f.box) (t:=t) (m:=x.m) k
    simp [position, y]

theorem defence_iff {x t f z} (ok : inspect x t f = some z) :
    (z.canWithhold = true ↔ ¬ Demand.OldLetter f.box t x.m ∧ ¬ Demand.Shown f.box t x.m) ∧
    (z.onLetter = some ⟨x.m,.mayAsk,true⟩ ↔
      Prior x.m t f ∧ ¬ Demand.OldLetter f.box t x.m ∧ ¬ Demand.Shown f.box t x.m) := by
  rw [← removed_iff ok]
  obtain ⟨_, _, rfl⟩ := (inspect_iff ..).mp ok
  refine ⟨WithoutLetter.delay .., ?_⟩
  cases g : seen f.box t x.m with
  | false => simp [position,g]
  | true =>
    have a := Demand.positions f.box t x.m g
    simp only [position,g,if_true, Option.some.injEq, true_and]
    constructor
    · intro e
      exact a.1.mp (congrArg Demand.Report.byAuthor e)
    · intro h
      have u := a.1.mpr h
      have v := a.2.2.2.mpr u
      have w : (Demand.decideAt f.box t x.m).move = x.m := rfl
      generalize Demand.decideAt f.box t x.m = r at w u v ⊢
      cases r
      simp_all



def add (f : Post) (m : Move) (who : Person) (d : Moment) : Post :=
  {f with letters := ⟨m,who,m.debtor,m.next,true,true,m.date,some d⟩ :: f.letters}

def Timely (m : Move) (t : Moment) (who : Person) (d : Moment) :=
  (who = m.old ∨ who = m.next) ∧ m.date.through d = true ∧ d.earlier t = true

theorem notice {m t f who d} (h : Settled m t f) (k : Timely m t who d) :
    Settled m t (add f m who d) ∧ Prior m t (add f m who d) := by
  obtain ⟨sender, send, before⟩ := k
  have delivered : Prior m t (add f m who d) := by
    refine ⟨_,List.mem_cons_self ..,?_,d,rfl,send,before⟩
    exact ⟨rfl,sender,rfl,rfl,rfl,.inr rfl,by simp [Moment.through]⟩
  refine ⟨⟨h.1,?_,.inr delivered⟩,delivered⟩
  intro l a relates y atY byCut
  rcases List.mem_cons.mp a with rfl | member
  · cases atY
    exact send
  exact h.2.1 l member relates y atY byCut

theorem prevention {x t f z who d} (ok : inspect x t f = some z)
    (timely : Timely x.m t who d) :
    ∃ w, inspect x t (add f x.m who d) = some w ∧ w.bearer = none := by
  obtain ⟨r,s,_⟩ := (inspect_iff ..).mp ok
  obtain ⟨a,b⟩ := notice s timely
  have e := (inspect_iff ..).mpr ⟨r,a,rfl⟩
  exact ⟨_,e,(removed_iff e).mpr b⟩



def deposit (x : Placement) (t : Moment) (v : Deposit.File) := do
  let s ← Bank.place x x.m.date
  guard (x.m.date.earlier t && v.date == t && v.debt == s.acquired.b)
  return Deposit.byLaw v && Deposit.ground v.context .dispute

theorem deposit_iff (x t v) : deposit x t v = some true ↔
    ∃ s, Bank.place x x.m.date = some s ∧ x.m.date.earlier t = true ∧ v.date = t ∧
      v.debt = s.acquired.b ∧ Deposit.Base v ∧
      Deposit.Available v.subject v.office.kind v.office.authorizedCourt ∧
      v.context.ready = true ∧ .dispute ∈ v.context.prevents ∧ Deposit.Apparent v.context := by
  have eq : (Deposit.Statutory v ∧ Deposit.Reason v.context .dispute) ↔
      Deposit.Base v ∧ Deposit.Available v.subject v.office.kind v.office.authorizedCourt ∧
      Deposit.Reason v.context .dispute :=
    ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1,_,h.2.2⟩,h.2.2⟩⟩
  cases h : Bank.place x x.m.date <;>
    simp [deposit,h,guard,Deposit.byLaw_iff,Deposit.ground_iff,eq,and_assoc] <;> intros <;> rfl

end Dogma.Cession.NoticeRisk
