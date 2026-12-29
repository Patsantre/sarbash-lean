import Dogma.ReplyRecourse




set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement.Writ.Requests
open Triangle Triangle.Notice.Attendance Warning

inductive Duty where | warn | join deriving Repr, DecidableEq

def horizon (h : Horizon) : Duty → Horizon
  | .warn => .paid
  | .join => h

def ground (r : Process) : Duty → Option (Key × Moment)
  | .warn => some (r.callId,r.called)
  | .join => r.suit

structure Order where
  duty : Duty
  actor : Person
  main : Person
  deal : Deal
  debt : Key
  document : Key
  since : Moment
  test : Horizon
  deriving Repr, DecidableEq

def make (x : Claim) (h : Horizon) (k : Duty) (z : Key × Moment) : Order :=
  let a := x.file.relation
  ⟨k,a.additional,a.debt.debtor,a.debt.deal,a.debt.key,z.1,z.2,horizon h k⟩


def attached (v : Mode) (x : Claim) (b : Notice.File) :=
  link v x b && (separate v b).suit.all (fun s =>
    s.deal==x.demand.deal && s.what==x.demand && x.demand.time.earlier s.time &&
    decide (s.uid∉oldIds x) && (x.file.papers s.uid).isNone)

def SameCase (v : Mode) (x : Claim) (b : Notice.File) :=
  (v=.suit → ∀ s,b.suit=some s → s=sameDocument x) ∧
  (∀ s,(separate v b).suit=some s → s.deal=x.demand.deal ∧ s.what=x.demand ∧
    x.demand.time.earlier s.time=true ∧ s.uid∉oldIds x ∧ x.file.papers s.uid=none)

theorem attached_iff (v x b) : attached v x b=true ↔ SameCase v x b := by
  have empty {α : Type} (z : Option α) : z.isNone=true ↔ z=none := by cases z <;> simp
  cases v <;> cases j : b.suit <;> simp [attached,SameCase,link,separate,j,Option.all,and_assoc,empty]


def issue (v : Mode) (h : Horizon) (x : Claim) (a : Notice.File) (c : Moment) (k : Duty) :=
  let b := Notice.seen a c
  if x.demand.time.through c && submitted x.file.relation x.demand && (k==.warn || attached v x b)
  then (ground (dossier v x b) k).map (make x h k)
  else none

theorem gate {α : Type} (b : Bool) (r : Option α) (y : α) :
    (if b then r else none)=some y ↔ b=true ∧ r=some y := by cases b <;> simp

theorem arises (v h x a c k o) : issue v h x a c k=some o ↔
    let b := Notice.seen a c
    x.demand.time.through c=true ∧ Incoming x.file.relation x.demand ∧
    (k=.warn ∨ SameCase v x b) ∧
    ∃ z,ground (dossier v x b) k=some z ∧ make x h k z=o := by
  simp [issue,gate,incoming,attached_iff,Option.map_eq_some',and_assoc]

theorem warning (v h x a c o) : issue v h x a c .warn=some o ↔
    x.demand.time.through c=true ∧ Incoming x.file.relation x.demand ∧
    make x h .warn (x.demand.uid,x.demand.time)=o := by
  cases v <;> simp [arises,ground,dossier,Notice.relation,process]

theorem joinder (v h x a c o) : issue v h x a c .join=some o ↔
    let b := Notice.seen a c
    x.demand.time.through c=true ∧ Incoming x.file.relation x.demand ∧
    SameCase v x b ∧
    ((v=.suit ∧ make x h .join (x.demand.uid,x.demand.time)=o) ∨
      (v=.ordinary ∧ ∃ s,a.suit=some s ∧ s.time.through c=true ∧ make x h .join (s.uid,s.time)=o)) := by
  cases v <;> cases e : a.suit <;>
    simp [arises,ground,dossier,Notice.relation,process,Notice.seen,e,Option.filter]
  split <;> simp_all

theorem independent (v h x a c k ls js full) :
    issue v h x {a with letters:=ls,joins:=js,complete:=full} c k=issue v h x a c k := by
  cases v <;> rfl

def next (c : Moment) : Moment := ⟨c.day,c.pos+1⟩


def stop (test : Horizon) (cash : Option Moment) (c : Moment) : Moment :=
  match test,cash with
  | .paid,some t => if t.through c then t else next c
  | _,_ => next c

theorem cutoff (h : Horizon) (k : Duty) (cash : Option Moment) (c t : Moment) :
    t.earlier (stop (horizon h k) cash c)=true ↔ t.through c=true ∧
    (k=.warn ∨ h=.paid → ∀ u,cash=some u → t.earlier u=true) := by
  have n : t.earlier (next c) = t.through c := Plural.Active.by_now t c
  cases cash with
  | none => cases k <;> cases h <;> simp [stop,horizon,n]
  | some u =>
    cases e : u.through c <;> cases k <;> cases h <;> simp [stop,horizon,n,e] <;>
      have w := Moment.through_iff u c <;>
      simp [e] at w <;> simp only [Moment.before_iff,Moment.through_iff] at * <;> omega

def records (b : Notice.File) : Duty → List DeliveryRecord
  | .warn => b.letters
  | .join => b.joins

def Done (r : Process) (b : Notice.File) (k : Duty) (z : Key × Moment) (limit : Moment) :=
  ∃ e∈records b k, Warning.Proper r e z.1 z.2 limit

def witness (r : Process) (b : Notice.File) (k : Duty) (z : Key × Moment) (limit : Moment) :=
  (records b k).any (fun e => good r e z.1 z.2 limit)

theorem performed (r b k z u) : witness r b k z u=true ↔ Done r b k z u := by
  simp [witness,Done,List.any_eq_true,good_iff]

inductive Status where | timely | late | absent deriving Repr, DecidableEq

def classify (r : Process) (b : Notice.File) (k : Duty) (z : Key × Moment) (u c : Moment) :=
  if witness r b k z u then Status.timely
  else if witness r b k z (next c) then Status.late else Status.absent

theorem timely (r b k z u c) : classify r b k z u c=.timely ↔ Done r b k z u := by
  simp [classify,←performed]
  split <;> simp

theorem late (r b k z u c) : classify r b k z u c=.late ↔
    ¬Done r b k z u ∧ Done r b k z (next c) := by
  cases e : witness r b k z u <;> simp [classify,←performed,e]

theorem absent (r b k z u c) : classify r b k z u c=.absent ↔
    ¬Done r b k z u ∧ ¬Done r b k z (next c) := by
  cases e : witness r b k z u <;> simp [classify,←performed,e]

structure Finding where
  order : Order
  applies : Bool
  state : Status
  deriving Repr, DecidableEq

def finding (x : Claim) (r : Process) (b : Notice.File) (h : Horizon)
    (cash : Option Moment) (c : Moment) (k : Duty) (z : Key × Moment) : Finding :=
  let u := stop (horizon h k) cash c
  ⟨make x h k z,z.2.earlier u,classify r b k z u c⟩



def inspect (v : Mode) (h : Horizon) (x : Claim) (a : Notice.File) (cash : Option Moment)
    (c : Moment) (k : Duty) :=
  let b := Notice.seen a c
  let r := dossier v x b
  if x.demand.time.through c && checked v x b then
    (ground r k).map (finding x r b h cash c k)
  else none

theorem inspection (v h x a cash c k y) : inspect v h x a cash c k=some y ↔
    let b := Notice.seen a c
    let r := dossier v x b
    x.demand.time.through c=true ∧ Seen v x b ∧
    ∃ z,ground r k=some z ∧ finding x r b h cash c k z=y := by
  simp [inspect,gate,recognized,Option.map_eq_some',and_assoc]

theorem prescribed {v h x a cash c k y} (ok : inspect v h x a cash c k=some y) :
    issue v h x a c k=some y.order := by
  obtain ⟨d,⟨l,u,i,_⟩,z,g,rfl⟩ := (inspection ..).mp ok
  refine (arises ..).mpr ⟨d,i,.inr ⟨l,?_⟩,z,g,rfl⟩
  intro e m
  obtain ⟨deal,q,t⟩ := u.1 e m
  exact ⟨deal,q,t,u.2.2.2.2 e.uid (by simp [Notice.added,EventKeys.opt,m])⟩



def Complied (h : Horizon) (r : Process) (b : Notice.File) (pay c : Moment) :=
  ∀ k z, ground r k=some z → z.2.earlier (stop (horizon h k) (some pay) c)=true →
    Done r b k z (stop (horizon h k) (some pay) c)

theorem required (h r b pay c) (d : r.called.earlier pay=true) (l : pay.through c=true) :
    Complied h r b pay c ↔
      (∃ e∈b.letters, Warning.Proper r e r.callId r.called pay) ∧
      ∀ i t,r.suit=some (i,t) → t.earlier (stop h (some pay) c)=true →
        ∃ e∈b.joins, Warning.Proper r e i t (stop h (some pay) c) := by
  have s : stop .paid (some pay) c=pay := by simp [stop,l]
  constructor
  · intro ok
    have w := ok .warn (r.callId,r.called) rfl
    simp only [horizon,s,d,true_implies] at w
    exact ⟨w,fun i t => ok .join (i,t)⟩
  · rintro ⟨w,j⟩ k ⟨i,t⟩ g
    cases k with
    | warn =>
      cases Option.some.inj g
      simp only [horizon,s]
      exact fun _ => w
    | join => exact j i t g

def Regular (h : Horizon) (r : Process) (pay : Moment) :=
  ∀ i t,r.suit=some (i,t) → r.called.through t=true ∧ (h=.paid → t≠pay)

theorem observation (h : Horizon) (r : Process) (b : Notice.File) (pay c : Moment) (u : Bool)
    (d : r.called.earlier pay=true) (l : pay.through c=true) :
    Warning.observed h r pay c b.letters b.joins=some u ↔
    Regular h r pay ∧ (u=true ↔ Complied h r b pay c) := by
  rw [required h r b pay c d l]
  cases h with
  | paid =>
    simp only [prior,l,true_and,Regular,stop,if_true,true_implies,←duties_iff]
    cases duties r pay b.letters b.joins <;> cases u <;> simp
  | review =>
    have reg : Regular .review r pay ↔ r.suit.all (fun e => r.called.through e.2)=true := by
      cases q : r.suit with
      | none => simp [Regular,Option.all,q]
      | some z => cases z; simp [Regular,Option.all,q]
    have j (t : Moment) : t.earlier (stop .review (some pay) c)=t.through c :=
      Plural.Active.by_now t c
    have yes := Warning.later r pay c b.letters b.joins
    simp only [l,true_and] at yes
    rw [reg]
    cases y : r.suit.all (fun e => r.called.through e.2) with
    | false => simp [Warning.observed,y]
    | true =>
      have g : ∀ i t,r.suit=some (i,t) → r.called.through t=true :=
        fun i t m => ((reg.mpr y) i t m).1
      rw [and_iff_right g] at yes
      simp only [j]
      unfold Warning.observed at yes ⊢
      simp only [l,y,Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false,Option.some.injEq,stop,next] at yes ⊢
      rw [←yes]
      cases u <;> cases informed r pay b.letters && joined r ⟨c.day,c.pos+1⟩ b.joins <;> simp


def Tested (v : Mode) (h : Horizon) (p : Payment) (es : List Answer) (a : Notice.File) (u : Bool) :=
  let b := Notice.seen a p.cut
  let r := dossier v p.x b
  posted p es=true ∧ Seen v p.x b ∧ noReuse v p es b=true ∧ Regular h r p.actual.time ∧
    (u=true ↔ Complied h r b p.actual.time p.cut)

theorem tested (v h p es a u) : attend v h p es a=some u ↔ Tested v h p es a u := by
  rw [Writ.observed]
  unfold Tested
  dsimp only
  by_cases f : posted p es=true
  · obtain ⟨d,l,_⟩ := parties p es f
    have t : (dossier v p.x (Notice.seen a p.cut)).called.earlier p.actual.time=true := by
      cases v <;> exact d
    rw [observation _ _ (Notice.seen a p.cut) _ _ _ t l]
  · simp [f]

def Omission (v : Mode) (h : Horizon) (p : Payment) (a : Notice.File) :=
  ∃ k y,inspect v h p.x a (some p.actual.time) p.cut k=some y ∧
    y.applies=true ∧ y.state≠.timely

theorem failed {v h p es a u} (ok : attend v h p es a=some u) :
    u=false ↔ Omission v h p a := by
  obtain ⟨f,s,_,_,g⟩ := (tested ..).mp ok
  obtain ⟨d,l,_⟩ := parties p es f
  have early : p.x.demand.time.through p.cut=true := by
    simp only [Moment.through_iff,Moment.before_iff] at d l ⊢
    omega
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have yes : u=true := by
      apply g.mpr
      intro k z groundZ applies
      apply (timely _ _ _ _ _ p.cut).mp
      apply Classical.byContradiction
      intro miss
      exact absent ⟨k,_,(inspection ..).mpr ⟨early,s,z,groundZ,rfl⟩,applies,miss⟩
    rw [yes] at no
    contradiction
  · rintro ⟨k,y,found,applies,miss⟩
    obtain ⟨_,_,z,groundZ,rfl⟩ := (inspection ..).mp found
    cases e : u with
    | false => rfl
    | true => exact (miss ((timely ..).mpr (g.mp e k z groundZ applies))).elim

end Dogma.Secondary.Correspondence.Settlement.Writ.Requests
