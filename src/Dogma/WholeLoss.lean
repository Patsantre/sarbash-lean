import Dogma.ImpedimentRecord



set_option autoImplicit false
namespace Dogma.Impediment.Price.Whole
open Surveys

def noneGiven (a : Sale) (e : Loss) :=
  volume a.owed.b e.when (earlier a e)==0

def allowed (a : Sale) (e : Loss) (t : Moment) :=
  Counter.pair a && noneGiven a e && Trace.ordered a.paid && a.owed.formed.through t && !blocked a.owed.initial &&
    later a.owed e t && a.title.isNone && a.paid.all (fun x => x.time != e.when)

def evaluate (a e t x) :=
  if allowed a e t then
    let r := receipts a e
    some (r,if Risk.faultByCreditor x then r.credited else 0)
  else none

theorem coverage (a e t x r n) :
    evaluate a e t x=some (r,n) ↔
    Counter.pair a=true ∧ noneGiven a e=true ∧ Trace.Admissible a.paid ∧ Main a.owed t ∧ Later a.owed e t ∧
    a.title=none ∧ (∀ y ∈ a.paid, y.time≠e.when) ∧
    (∃ k, Received a.counter e.when (earlier a e) k ∧ Balances a.counter.units k r) ∧
    n=(if x.faultByCreditor then r.credited else 0) := by
  rw [← paid]
  cases i : a.title <;> simp [i,evaluate,allowed,Main,Trace.ordered_iff,afterwards,Defects.if_result,
    List.all_eq_true,and_assoc]
  repeat' intro
  subst r
  exact eq_comm

theorem bound (a e t x r n) (h : evaluate a e t x=some (r,n)) :
    n≤a.counter.units ∧ n≤r.credited ∧ r.credited+r.extra=volume a.counter e.when (earlier a e) ∧
    (0<n → x.faultByCreditor=true) := by
  obtain ⟨_,_,_,_,_,_,_,⟨k,q,u⟩,rfl⟩ := (coverage ..).mp h
  rw [(received_iff ..).mpr q]
  unfold Balances at u
  cases i : x.faultByCreditor <;> simp [i] <;> omega


theorem former (a e t x) :
    Counter.evaluate a e t x=(if a.owed.b.units=1 then evaluate a e t x else none) := by
  by_cases one : a.owed.b.units=1 <;>
    simp [Counter.evaluate,evaluate,Counter.linked,allowed,Counter.remainsDue,noneGiven,one]

def together (u v : Survey) (t : Moment) :=
  u.duty==v.duty && u.duty.debtor != u.duty.creditor && u.personal==v.personal &&
  u.duty.conduct==Mode.doAct && u.date.earlier v.date && v.date.through t

theorem sizeGate (u v t) : linked u v t=true ↔ together u v t=true ∧ u.duty.units=1 := by
  simp only [linked,together,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨⟨⟨a,n⟩,b⟩,d⟩ => ⟨⟨⟨a,b⟩,d⟩,n⟩,
    fun ⟨⟨⟨a,b⟩,d⟩,n⟩ => ⟨⟨⟨a,n⟩,b⟩,d⟩⟩

def checked (u v : Survey) (a : Sale) (e : Loss) (t : Moment) :=
  together u v t && examine u==.possible && examine v==.physicalLoss &&
  a.owed==origin u && e==v.loss && noneGiven a e

def Verified (u v : Survey) (a : Sale) (e : Loss) (t : Moment) :=
  together u v t=true ∧ (∃ p ∈ u.routes, Meets u.duty u.personal p) ∧
  v.complete=true ∧ v.permanent=true ∧
  (¬∃ p ∈ v.routes, Meets v.duty v.personal {p with legal:=true}) ∧
  a.owed=origin u ∧ e=v.loss ∧
  volume a.owed.b e.when (earlier a e)=0

theorem physical (u v a e t) : checked u v a e t=true ↔ Verified u v a e t := by
  simp only [checked,Verified,Bool.and_eq_true,beq_iff_eq,noneGiven,can,lost,and_assoc]

theorem gate (u v) (a : Sale) (e t) (k : a.owed.b.units=1) :
    Record.checked u v a e t = checked u v a e t := by
  rw [Bool.eq_iff_iff,Record.physical,physical]
  unfold Record.Verified Verified
  rw [sizeGate]
  constructor
  · rintro ⟨⟨g,_⟩,p,q,x,j,l,b,_,w⟩
    exact ⟨g,p,q,x,j,l,b,w⟩
  · rintro ⟨g,p,q,x,j,l,b,w⟩
    have un : u.duty.units=1 := by rw [l] at k; exact k
    exact ⟨⟨g,un⟩,p,q,x,j,l,b,k,w⟩

def retained (u v a e t x) :=
  if checked u v a e t then evaluate a e t x else none

theorem goods (u v a e t x b n) : retained u v a e t x=some (b,n) ↔
    Verified u v a e t ∧ evaluate a e t x=some (b,n) := by
  cases k : checked u v a e t <;> simp [retained,← physical,k]


theorem restricted (u v a e t x) :
    Record.retained u v a e t x =
      (if a.owed.b.units=1 then retained u v a e t x else none) := by
  by_cases one : a.owed.b.units=1
  · simp only [Record.retained,retained,gate u v a e t one,former,if_pos one]
  · simp [Record.retained,former,one]

theorem missing {u v a e t x b n} (h : retained u v a e t x=some (b,n)) :
    Record.retained u v a e t x=none ↔ 1<a.owed.b.units := by
  obtain ⟨_,p⟩ := (goods ..).mp h
  have pos := (coverage ..).mp p |>.1
  simp [Counter.pair] at pos
  rw [restricted,h]
  split <;> simp <;> omega

theorem issue (u v a e t x b n) :
    retained u v a e t x=some (b,n) ↔
    Verified u v a e t ∧ Counter.pair a=true ∧ Trace.Admissible a.paid ∧
    Main a.owed t ∧ Later a.owed e t ∧ a.title=none ∧ (∀ y ∈ a.paid, y.time≠e.when) ∧
    (∃ k, Received a.counter e.when (earlier a e) k ∧ Balances a.counter.units k b) ∧
    n=(if x.faultByCreditor then b.credited else 0) := by
  rw [goods,coverage]
  constructor
  · rintro ⟨p,s,_,z⟩
    exact ⟨p,s,z⟩
  · rintro ⟨p,s,z⟩
    have k := p.2.2.2.2.2.2.2
    exact ⟨p,s,by simp [noneGiven,k],z⟩

theorem conditional {u v a e t x b n} (h : retained u v a e t x=some (b,n)) :
    n ≤ a.counter.units ∧ b.credited+b.extra=volume a.counter e.when (earlier a e) ∧
    (0<n ↔ x.faultByCreditor=true ∧ 0<b.credited) := by
  have q := (goods ..).mp h
  obtain ⟨k,_,l,_⟩ := bound _ _ _ _ _ _ q.2
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (coverage ..).mp q.2
  exact ⟨k,l,by cases x.faultByCreditor <;> simp⟩

theorem actual (r : Reading) {u v a e t x b n}
    (h : retained u v a e t x=some (b,n)) :
    byRoutes r a.owed v t x=some (settleLoss r x) ∧
    decideAt r a.owed e t x=some (settleLoss r x) := by
  obtain ⟨⟨_,_,co,_,no,_,ev,_⟩,p,_,⟨f,d⟩,j,_⟩ := (issue ..).mp h
  have go : decideAt r a.owed e t x=some (settleLoss r x) := by
    simp [decideAt,f,d,(afterwards ..).mpr j]
  have pos : 0<a.owed.b.units ∧ a.owed.b.conduct=.doAct := by
    simp [Counter.pair,and_assoc] at p
    obtain ⟨n,_,_,_,_,_,_,_,_,_,c,_⟩ := p
    exact ⟨n,c⟩
  subst e
  have q : v.ready a.owed t=true := by
    simp only [Survey.ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true']
    exact ⟨⟨⟨⟨⟨⟨j.1,j.2.2.1⟩,j.2.2.2.1⟩,f⟩,d⟩,pos.1⟩,pos.2⟩
  have impossible : v.possibleWithoutBan=false := by
    apply Bool.eq_false_iff.mpr
    intro k
    obtain ⟨i,m,y⟩ := List.any_eq_true.mp k
    exact no ⟨i,m,(means ..).mp y⟩
  exact ⟨by simp [byRoutes,q,co,impossible,go],go⟩

end Dogma.Impediment.Price.Whole
