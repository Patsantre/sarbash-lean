import Dogma.OffsetClockLater
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

def beforeMoney (t : Terms) : Observation :=
  (t.debt-size t 0,0,size t 0,size t 0,none)

def spent (t : Terms) := apply ({} : Register.Ledger) (applied (size t 0)).action
def over (t : Terms) : Observation :=
  (t.debt-size t 0,0,size t 0,size t 0,some (2,.recorded (.payment 17)))
def ArrivedFirst (t : Terms) := t.receipt.earlier (fromLife (payment t))=true

theorem bigger (t) (ok : Proper t) :
    0<size t 0 ∧ t.posted≤size t 0 ∧ (size t 0+t.amount≤t.debt ↔ size t 0=t.posted) := by
  obtain ⟨a,b⟩ := ok
  unfold size at *
  omega

theorem notCredited (t) (s : Register.Ledger) (extra : t.debt<used s 17+t.amount) :
    Audit.row (cabinet t) (registry t) {} s (transfer t)=.error (.recorded (.payment 17)) := by
  have none : inspect (registry t) {} s (transfer t)=Option.none := by
    cases a : inspect (registry t) {} s (transfer t) with
    | none => rfl
    | some z =>
      change cash (registry t) s (transfer t) ⟨17,2,1,.money 9,t.amount⟩=some z at a
      obtain ⟨c,b,reg,_,_,_,qualifies,le,_⟩ := (cash_iff ..).mp a
      change some (notified t).d.passive=some c at reg
      cases Option.some.inj reg
      change t.amount ≤ t.debt-used s 17 at le
      have pos : 0<t.amount := qualifies.2.2.2
      omega
  have att : attached (cabinet t) (registry t) (transfer t)=Option.none := rfl
  simp only [Audit.row,att,decideRow,none]
  rfl

theorem earlier (t) (h : Regular t) (ok : Proper t) (ord : ArrivedFirst t) (d) :
    on t d=some (if (fromLife (payment t)).through d then
        if size t 0=t.posted then both t else over t
      else if t.receipt.through d then beforeMoney t else beginAt t) := by
  have post := netRow t h {} rfl rfl (size t 0) rfl (bigger _ ok).1
  unfold ArrivedFirst at ord
  have ordered : Trace.ordered [delivery t,transfer t]=true := by
    simp [Trace.ordered,transfer,delivery,ord]
  have first := (Moment.before_iff ..).mp ord
  have eq : through (tape t) d=
      if (fromLife (payment t)).through d then [delivery t,transfer t] else
      if t.receipt.through d then [delivery t] else [] := by
    simp only [tape,ord,if_true]
    by_cases a : (fromLife (payment t)).through d=true
    · have b : t.receipt.through d=true := by rw [Moment.through_iff] at a ⊢;omega
      simp [through,List.filter_cons,transfer,delivery,a,b]
    simp [through,List.filter_cons,transfer,delivery,a]
  have spentMoney : used (spent t) 17=size t 0 := by simp [spent,used,applied,apply]
  unfold on now explainAll
  rw [eq]
  by_cases late : (fromLife (payment t)).through d=true
  · simp only [if_pos late,if_true,ordered,advance,post,Option.map]
    by_cases agrees : size t 0=t.posted
    · have paid := payRow t h (spent t) (by rw [spentMoney];exact (bigger _ ok).2.2.mpr agrees)
      unfold spent at paid
      rw [paid]
      simp [agrees,both,room,used,notified,Hearing.Examples.money,apply,credited,applied,Nat.sub_sub]
    · have bad := notCredited t (spent t) (by
        rw [spentMoney];have u := (bigger _ ok).2.2;omega)
      unfold spent at bad
      rw [bad]
      simp [agrees,over,room,used,notified,Hearing.Examples.money,apply,applied,transfer]
  by_cases early : t.receipt.through d=true
  · have po : Trace.ordered [delivery t]=true := rfl
    simp [late,early,po,advance,post,beforeMoney,room,used,notified,Hearing.Examples.money,apply,applied]
  simp [late,early,Trace.ordered,advance,beginAt,room,used,notified,Hearing.Examples.money]

theorem tied (t) (same : t.receipt=fromLife (payment t)) (d)
    (seen : t.receipt.through d=true) : on t d=none := by
  rw [same] at seen
  have no (a : Moment) : a.earlier a=false := by simp [Moment.earlier]
  simp [on,now,explainAll,through,tape,delivery,transfer,same,no,List.filter_cons,seen,Trace.ordered]
end Dogma.Offset.Clock
