import Dogma.Redress
import Dogma.ReactionCases




set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile
open Exchange

def shown (a : Case) (t : Moment) := a.xs.filter fun x => x.time.through t

def duty (a : Case) (h : Harm) := newDuty (timedLoss a h).1 (timedLoss a h).2

def paidSince (a : Case) (h : Harm) (t : Moment) :=
  (shown a t).filter fun e => h.lossAt.through e.time

def dated (a : Case) (h : Harm) (v : Choice) (t : Moment) :=
  (shown a t).all fun e =>
    (!(v.declaration.time.through t) || (e.uid != v.declaration.uid && e.time != v.declaration.time)) &&
    (!(e.deal==h.deal && e.what.forKey==h.id) ||
      ((duty a h).direct e && (h.lossAt.earlier e.time && e.time==h.settledAt)))

theorem dated_iff (a h v t) : dated a h v t=true ↔
    ∀ e ∈ a.xs, e.time.through t=true →
      (v.declaration.time.through t=true → e.uid≠v.declaration.uid ∧ e.time≠v.declaration.time) ∧
      (e.deal=h.deal → e.what.forKey=h.id →
        Qualifies (duty a h) e ∧ h.lossAt.earlier e.time=true ∧ e.time=h.settledAt) := by
  simp only [dated,shown,List.all_eq_true,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true,beq_iff_eq,bne_iff_ne,direct_iff]
  apply forall_congr';intro e
  constructor
  · intro z i d
    obtain ⟨p,q⟩ := z ⟨i,d⟩
    exact ⟨fun k => p.resolve_left (by simp [k]),fun x y => q.resolve_left (by simp [x,y])⟩
  rintro z ⟨i,d⟩
  obtain ⟨p,q⟩ := z i d
  constructor
  · cases k : v.declaration.time.through t
    · exact .inl rfl
    · exact .inr (p k)
  by_cases g : e.deal=h.deal ∧ e.what.forKey=h.id
  · exact .inr (q g.1 g.2)
  exact .inl (by by_cases k : e.deal=h.deal
                 · have p : e.what.forKey ≠ h.id := fun x => g ⟨k,x⟩
                   simp [p]
                 · simp [k])

def consistent (a : Case) (h : Harm) (v : Choice) (t : Moment) :=
  linkedTo a h && timeTest a h t && decide (0<h.amount) &&
    Trace.ordered (shown a t) && dated a h v t &&
    volume (duty a h) t (paidSince a h t)==(measured h t).received &&
    decide ((measured h t).received≤h.amount)

theorem consistent_iff (a h v t) : consistent a h v t=true ↔
    linkedTo a h=true ∧ timeTest a h t=true ∧ 0<h.amount ∧
    Trace.Admissible (shown a t) ∧ dated a h v t=true ∧
    Received (duty a h) t (paidSince a h t) (measured h t).received ∧
    (measured h t).received≤h.amount := by
  simp [consistent,Trace.ordered_iff,←received_iff,and_assoc]

def audit (u : Attachment) (a : Case) (h : Harm) (v : Choice) (t : Moment) (risk : Bool) :=
  if consistent a h v t then some (once u a v t risk h) else none

theorem compare (u a h v t r n) :
    audit u a h v t r=some n ↔ consistent a h v t=true ∧
      demand (timedLoss a h).1 t (timedLoss a h).2 h.generalTests (shown a t)=some n := by
  cases k : consistent a h v t
  · simp [audit,k]
  obtain ⟨l,w,pos,good,_,j,_⟩ := (consistent_iff ..).mp k
  have g : consequence (timedLoss a h).1 t (timedLoss a h).2 h.generalTests=some (duty a h) := by
    obtain ⟨_,x,y,_⟩ := (time_iff ..).mp w
    simp only [linkedTo,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc] at l
    obtain ⟨_,b,_,d,e,z,o,p⟩ := l
    simp [cause,duty,timedLoss,Interest,Moment.inside,x,y,b,d,e,z,o,p,pos]
  have same : linkedTo a (measured h t)=true := l
  have q : demand (timedLoss a h).1 t (timedLoss a h).2 h.generalTests (shown a t)=
      some (h.amount-(measured h t).received) :=
    (demand_iff ..).mpr ⟨_,g,good,_,j,rfl⟩
  simp only [audit,k,if_true,q,(no_duplicate ..).1,current,w,general,same,true_and]
  rfl

theorem account (u a h v t r n) (ok : audit u a h v t r=some n) :
    n+volume (duty a h) t (paidSince a h t)=h.amount := by
  obtain ⟨k,_⟩ := (compare ..).mp ok
  obtain ⟨l,w,_,_,_,j,le⟩ := (consistent_iff ..).mp k
  have same : linkedTo a (measured h t)=true := l
  have eq : h.amount-(measured h t).received=n := by
    simp only [audit,k,if_true,(no_duplicate ..).1,current,w,general,same,Option.some.injEq] at ok
    exact ok
  rw [(received_iff ..).mpr j]
  omega

namespace Test
open Exchange.Trials

def money (n : Nat) (t : Moment := ⟨2,1⟩) := sent (duty ordinary loss) n 12 t

def query (xs : List (Item Delivery)) (n : Nat) (t : Moment := ⟨2,3⟩) (u := Attachment.both) :=
  audit u {ordinary with xs:=xs} {loss with received:=n} {chosen .abandon with declaration:={(chosen .abandon).declaration with time:=⟨2,2⟩}} t false

theorem mismatch :
    query [money 6] 0=none ∧ query [] 6=none ∧
    query [money 6] 6 ⟨2,0⟩=some 10 ∧ query [money 6] 6 ⟨2,1⟩=some 4 ∧
    query [money 6] 6 ⟨2,1⟩ .refusal=some 4 ∧
    query [money 10] 10=some 0 ∧ query [money 11] 11=none ∧
    query [money 6 ⟨2,2⟩] 6=none ∧ query [money 6 ⟨2,0⟩] 6=none ∧
    query [{money 6 with uid:=9}] 6=none ∧
    query [{money 6 with what:={(money 6).what with recipient:=2}}] 6=none ∧
    query [sent (goods 4) 4 12 ⟨2,1⟩] 6=none ∧
    query [sent (goods 4) 4 12 ⟨2,1⟩] 0=some 10 := by decide
end Test
end Dogma.Redress.ExchangeFile
