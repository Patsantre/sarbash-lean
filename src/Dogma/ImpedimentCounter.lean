import Dogma.ImpedimentPrice



set_option autoImplicit false
namespace Dogma.Impediment.Price.Counter
def pair (a : Sale) :=
  let b := a.owed.b
  let c := a.counter
  decide (0<b.units ∧ 0<c.units) && b.basis==Ground.agreement && c.basis==Ground.agreement &&
  b.source==c.source && b.key != c.key && b.deal==c.deal && b.debtor != b.creditor &&
  b.debtor==c.creditor && b.creditor==c.debtor &&
  b.conduct==Mode.doAct && c.conduct==Mode.doAct


def remainsDue (a : Sale) (e : Loss) :=
  a.owed.b.units==1 && volume a.owed.b e.when (earlier a e)==0

def linked (a : Sale) (e : Loss) (t : Moment) :=
  pair a && remainsDue a e && Trace.ordered a.paid && a.owed.formed.through t && !blocked a.owed.initial &&
    later a.owed e t && a.title.isNone && a.paid.all (fun x => x.time != e.when)

def evaluate (a e t x) :=
  if linked a e t then
    let r := receipts a e
    some (r,if Risk.faultByCreditor x then r.credited else 0)
  else none

theorem coverage (a e t x r n) :
    evaluate a e t x=some (r,n) ↔
    pair a=true ∧ remainsDue a e=true ∧ Trace.Admissible a.paid ∧ Main a.owed t ∧ Later a.owed e t ∧
    a.title=none ∧ (∀ y ∈ a.paid, y.time≠e.when) ∧
    (∃ k, Received a.counter e.when (earlier a e) k ∧ Balances a.counter.units k r) ∧
    n=(if x.faultByCreditor then r.credited else 0) := by
  rw [← paid]
  cases i : a.title <;> simp [i,evaluate,linked,Main,Trace.ordered_iff,afterwards,Defects.if_result,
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

theorem original (a e t x) (q : Domain a e t) (u : remainsDue a e=true) (d : ∀ y ∈ a.paid,y.time≠e.when) :
    evaluate a e t x=some (receipts a e,barred .specificFault a e t x) := by
  have p := (domain ..).mpr q
  obtain ⟨c,b,l,k,y⟩ := q
  have z : pair a=true := by
    simp only [Pair] at c
    obtain ⟨s,u,h,w,j,r,m,f,v,i,n,g,_⟩ := c
    simp [pair,s,u,h,w,j,r,m,f,v,i,n,g]
    rwa [← v,← i]
  have t₁ : linked a e t=true := by
    simp [linked,z,u,Trace.ordered_iff,b,Main,afterwards,k,y,List.all_eq_true,d]
    exact ⟨l,d⟩
  simp [evaluate,t₁,barred,p]
end Dogma.Impediment.Price.Counter
