import Dogma.ReplyDocket





set_option autoImplicit false
namespace Dogma.Secondary.AnswerTurn
open Correspondence

inductive Effect where
  | keep
  | replace
  deriving DecidableEq, Repr

def supersedes (t : Moment) (old fresh : Answer) : Bool :=
  old.what.received.any fun u =>
    fresh.what.received.any fun v => u.earlier v && v.earlier t

def Later (t : Moment) (old fresh : Answer) : Prop :=
  ∃ u v, old.what.received=some u ∧ fresh.what.received=some v ∧
    u.earlier v=true ∧ v.earlier t=true

theorem later_iff (t old fresh) :
    supersedes t old fresh=true ↔ Later t old fresh := by
  cases h : old.what.received <;> cases k : fresh.what.received <;>
    simp [supersedes,Later,h,k,Option.any]

def effective (p : Effect) (t : Moment) (es : List Answer) : List Answer :=
  match p with
  | .keep => es
  | .replace => es.filter fun e => !(es.any (supersedes t e))

theorem effective_iff (p t es e) :
    e ∈ effective p t es ↔ e ∈ es ∧
      (p=.keep ∨ ¬∃ r ∈ es, Later t e r) := by
  have flip (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> decide
  cases p <;> simp only [effective,List.mem_filter,flip,List.any_eq_true,later_iff] <;> simp

def gate (p : Effect) (a : Series) : Nat :=
  let t := a.demand.time
  let c := a.file.history.request
  if expired .receipt c (letters a) t then c.what.amount
  else declined t (effective p t (letters a))


theorem originalPrice (a : Series) : gate .keep a = price .receipt a := rfl

def preliminaryAt (p : Effect) (a : Series) : Option Nat :=
  if acceptable .primary a then some (gate p a) else none

theorem originalCheck (a : Series) :
    preliminaryAt .keep a = preliminary .primary .receipt a := rfl



def Ground (p : Effect) (a : Series) (z : Nat) : Prop :=
  let t := a.demand.time
  let c := a.file.history.request
  z ≤ c.what.amount ∧
    ((∃ d, c.what.deadline=some d ∧ d.earlier t=true ∧
       ¬∃ e ∈ letters a, ∃ u, e.what.received=some u ∧ u.through d=true) ∨
     ∃ e ∈ letters a, ∃ u, e.what.received=some u ∧ u.earlier t=true ∧
       z ≤ e.what.refused ∧ (p=.keep ∨ ¬∃ r ∈ letters a, Later t e r))

theorem gate_le (p : Effect) (a : Series) (h : Well .primary a) :
    gate p a ≤ a.file.history.request.what.amount := by
  unfold gate
  dsimp only
  split
  · exact Nat.le_refl _
  by_cases hp : 0 < declined a.demand.time (effective p a.demand.time (letters a))
  · obtain ⟨e,m,_,_,_,le⟩ := (refused _ _ _ hp).mp (Nat.le_refl _)
    have k := h.2.2.2.2.2.2.2.2.2 e ((effective_iff ..).mp m).1
    simp only [linkedTo,Bool.and_eq_true] at k
    exact Nat.le_trans le ((valid_iff ..).mp k.1.1.1).2.2.2.2.2.1
  omega

theorem gate_iff (p : Effect) (a : Series) (h : Well .primary a)
    (z : Nat) (pos : 0<z) : z ≤ gate p a ↔ Ground p a z := by
  have x : z ≤ gate p a ↔ z ≤ a.file.history.request.what.amount ∧ z ≤ gate p a :=
    ⟨fun k => ⟨Nat.le_trans k (gate_le _ _ h),k⟩,And.right⟩
  rw [x]
  apply and_congr_right
  intro bound
  have late : expired .receipt a.file.history.request (letters a) a.demand.time=true ↔
      ∃ d, a.file.history.request.what.deadline=some d ∧ d.earlier a.demand.time=true ∧
        ¬∃ e ∈ letters a, ∃ u, e.what.received=some u ∧ u.through d=true :=
    withoutAnswer .receipt ..
  rw [←late]
  cases s : expired .receipt a.file.history.request (letters a) a.demand.time with
  | true => simp [gate,s,bound]
  | false =>
    simp only [gate,s,Bool.false_eq_true,if_false,false_or,refused _ _ _ pos,effective_iff]
    constructor
    · rintro ⟨e,⟨m,k⟩,u,d,b,l⟩
      exact ⟨e,m,u,d,b,l,k⟩
    · rintro ⟨e,m,u,d,b,l,k⟩
      exact ⟨e,⟨m,k⟩,u,d,b,l⟩


def Extent (p : Effect) (a : Series) (n : Nat) : Prop :=
  ∀ z, 0<z → (z ≤ n ↔ Ground p a z)

theorem extent_iff (p a n) (h : Well .primary a) :
    gate p a=n ↔ Extent p a n := by
  constructor
  · rintro rfl
    exact gate_iff _ _ h
  · intro k
    have eq (z) (pos : 0<z) := (gate_iff p a h z pos).trans (k z pos).symm
    exact Nat.le_antisymm
      (Nat.le_of_not_lt fun bad => Nat.not_succ_le_self n
        ((eq (n+1) (Nat.succ_pos _)).mp bad))
      (Nat.le_of_not_lt fun bad => Nat.not_succ_le_self _
        ((eq (gate p a+1) (Nat.succ_pos _)).mpr bad))

theorem preliminary_iff (p a n) :
    preliminaryAt p a=some n ↔ Well .primary a ∧ Extent p a n := by
  cases k : acceptable .primary a with
  | false => simp [preliminaryAt,←fit,k]
  | true =>
    have h := (fit ..).mp k
    simp [preliminaryAt,k,h,extent_iff p a n h]



theorem pending (a : Series) (e r : Answer) (two : letters a=[e,r])
    (wait : r.what.received=none) : gate .replace a=gate .keep a := by
  have self : supersedes a.demand.time e e=false := by
    cases he : e.what.received with
    | none => simp [supersedes,he,Option.any]
    | some u => simp [supersedes,he,Option.any,Moment.earlier]
  have l : supersedes a.demand.time e r=false := by
    cases he : e.what.received <;> simp [supersedes,wait,he,Option.any]
  have k (q) : supersedes a.demand.time r q=false := by simp [supersedes,wait,Option.any]
  simp [gate,effective,two,List.filter,self,k,l]




theorem twoReceived (a : Series) (e r : Answer) (two : letters a=[e,r])
    (d u v : Moment) (endAt : a.file.history.request.what.deadline=some d)
    (first : e.what.received=some u) (ontime : u.through d=true)
    (second : r.what.received=some v) (later : u.earlier v=true)
    (before : v.earlier a.demand.time=true) :
    gate .keep a=max e.what.refused r.what.refused ∧ gate .replace a=r.what.refused := by
  have notLate : expired .receipt a.file.history.request (letters a) a.demand.time=false := by
    simp [expired,two,endAt,Option.any,timely,date,first,ontime]
  have back : v.earlier u=false := by
    cases k : v.earlier u with
    | false => rfl
    | true =>
      simp only [Moment.before_iff] at k later
      omega
  have self : v.earlier v=false := by simp [Moment.earlier]
  rw [two] at notLate
  simp [gate,notLate,two,effective,List.filter,supersedes,first,second,Option.any,later,
    before,back,self,Moment.trans later before,declined,denied]

end Dogma.Secondary.AnswerTurn
