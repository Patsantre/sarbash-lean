import Dogma.OffsetClockActs
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

abbrev Observation := Nat × Nat × Nat × Nat × Option (Key × Issue)
def beginAt (t : Terms) : Observation := (t.debt,0,0,0,none)
def afterPay (t : Terms) : Observation := (t.debt-t.amount,t.amount,0,0,none)
def both (t : Terms) : Observation := (t.debt-t.amount-t.posted,t.amount,t.posted,t.posted,none)
def MoneyFirst (t : Terms) := (fromLife (payment t)).earlier t.receipt=true

def asPaid (t : Terms) := apply ({} : Register.Ledger) (credited t).action

theorem transferFirst (t) (h : Regular t) :
    Audit.row (cabinet t) (registry t) {} {} (transfer t)=.ok (credited t) := by
  apply payRow t h
  change 0+t.amount≤t.debt
  simpa using h.fits

theorem posting (t) (h : Regular t) (ok : Proper t) :
    Audit.row (cabinet t) (registry t) {} (asPaid t) (delivery t)=.ok (applied t.posted) := by
  have inc : used (asPaid t) 17=t.amount := by simp [asPaid,credited,apply,used]
  refine netRow t h (asPaid t) rfl rfl _ ?_ ok.2
  rw [inc,ok.1]

theorem laterTape (t) (ord : MoneyFirst t) :
    tape t=[transfer t,delivery t] := by
  have early : t.receipt.earlier (fromLife (payment t))≠true := by
    intro bad
    have u := (Moment.before_iff ..).mp bad
    have v := (Moment.before_iff ..).mp ord
    omega
  simp [tape,early]

theorem later (t) (h : Regular t) (ok : Proper t) (ord : MoneyFirst t) (d : Moment) :
    on t d=some (if t.receipt.through d then both t else
      if (fromLife (payment t)).through d then afterPay t else beginAt t) := by
  have paid := transferFirst _ h
  have post := posting _ h ok
  have ordered : Trace.ordered [transfer t,delivery t]=true := by
    unfold MoneyFirst at ord
    simp [Trace.ordered,transfer,delivery,ord]
  have first := (Moment.before_iff ..).mp ord
  have eq : through (tape t) d=
      if t.receipt.through d then [transfer t,delivery t] else
      if (fromLife (payment t)).through d then [transfer t] else [] := by
    rw [laterTape t ord]
    by_cases a : t.receipt.through d=true
    · have b : (fromLife (payment t)).through d=true := by
        rw [Moment.through_iff] at a ⊢;omega
      simp [through,List.filter_cons,transfer,delivery,a,b]
    simp [through,List.filter_cons,transfer,delivery,a]
  unfold on now explainAll
  rw [eq]
  by_cases late : t.receipt.through d=true
  · simp only [if_pos late,if_true,ordered,advance,paid,Option.map]
    unfold asPaid at post
    rw [post]
    simp [both,room,used,notified,Hearing.Examples.money,apply,credited,applied,Nat.sub_sub]
  by_cases early : (fromLife (payment t)).through d=true
  · have po : Trace.ordered [transfer t]=true := rfl
    simp [late,early,po,advance,paid,afterPay,room,used,notified,Hearing.Examples.money,
      apply,credited]
  simp [late,early,Trace.ordered,advance,beginAt,room,used,notified,Hearing.Examples.money]
end Dogma.Offset.Clock
