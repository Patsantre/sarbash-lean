import Dogma.OffsetClockBook
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Revision Integrated Register

structure Regular (t : Terms) : Prop where
  first : (fromLife start).through t.sent=true
  sent : t.sent.through t.receipt=true
  active : t.available.through t.receipt=true
  pay : (fromLife start).earlier (fromLife (payment t))=true
  order : (fromLife (payment t)).earlier (fromLife (booking t))=true
  amount : 0<t.amount
  fits : t.amount≤t.debt

def Sync (t : Terms) := t.receipt=fromLife (booking t)
def size (t : Terms) (paid : Nat) := min (t.debt-paid) (min t.asks t.face)
def Proper (t : Terms) := t.posted=size t t.amount ∧ 0<t.posted
def Written (t : Terms) (d : Nat) := ∃ z, Integrated.evaluate (old t d) journal=.ok z
def priorValue (t : Terms) (d : Nat) :=
  if t.postDay≤d then (t.debt-t.amount-t.posted,t.amount,t.posted,0)
  else if t.cashDay≤d then (t.debt-t.amount,t.amount,0,0)
  else (t.debt,0,0,0)

theorem days (t) (h : Regular t) : 1≤t.cashDay ∧ t.cashDay≤t.postDay := by
  have a := (Moment.before_iff ..).mp h.pay
  have b := (Moment.before_iff ..).mp h.order
  simp only [start,payment,booking,fromLife] at a b
  omega

theorem full (t) (h : Regular t) (d) (le : t.postDay≤d) :
    Life.visible (history t d).raw=[start,payment t,booking t] := by
  have order := days t h
  simp [Life.visible,history,start,payment,booking,List.filter_cons,
    show t.cashDay≤d by omega,show 1≤d by omega,le]

theorem whole (t) (h : Regular t) (ok : Written t t.postDay) :
    Proper t ∧ t.receipt.through (fromLife (booking t))=true ∧
    t.available.through (fromLife (booking t))=true ∧ t.known.through (fromLife (booking t))=true := by
  obtain ⟨z,k⟩ := ok
  have chk : Notice.check (history t t.postDay) (docs t)=.ok () :=
    (Revision.accepted (Integrated.graph.mp k).1.primary).2.1
  have cut : Life.visible (history t t.postDay).raw=
      [start,payment t]++[booking t] := full _ h _ (Nat.le_refl _)
  have posted : (booking t).fact=.offsetApplied 2 t.posted := rfl
  obtain ⟨j,s,v⟩ := (Notice.check_iff.mp chk) [start,payment t] (booking t) [] _ _ cut posted
  have jd : j=8 := Option.some.inj (v.ref.symm.trans (show (docs t).ref (booking t).id=some 8 from rfl))
  subst j
  let a : Mixed.B.Statement := ⟨18,2,t.asks,some (paper t.receipt),paper t.known,
    some true,some true,some true,some true,some true⟩
  have st : s=a := Option.some.inj (v.statement.symm.trans (show (docs t).statements 8=some a from rfl))
  subst s
  have limit := Notice.wholeAmount chk rfl cut posted v.ref v.statement
  refine ⟨⟨?_,v.positive⟩,?_,?_,?_⟩
  · change t.posted=min (t.debt-t.amount) (min (t.asks-0) (t.face-0)) at limit
    exact limit
  · obtain ⟨date,w,ready⟩ := v.paper.service
    change some (paper t.receipt)=some date at w
    cases Option.some.inj w
    exact (throughEvent ..).mpr ready
  · exact (throughEvent ..).mpr v.paper.available
  · have q := v.paper.paper
    change (if (Compare.A.atEvent (booking t)).before (paper t.known) then none else some a)=some a at q
    split at q
    · contradiction
    · rename_i no
      exact (throughEvent ..).mpr (Bool.eq_false_iff.mpr no)

theorem projection (t) (h : Regular t) (good : Proper t) (d v) :
    oldDay t d=some v ↔ Written t d ∧ v=priorValue t d := by
  have amt := h.amount
  have fits := h.fits
  have order := days t h
  have pr := good.1
  unfold size at pr
  rw [Ledger.prior_iff]
  apply and_congr_right
  intro _
  have pos : 0<min t.debt t.amount := by omega
  have rem : min (t.debt-t.amount) t.posted=t.posted := by omega
  by_cases late : t.postDay≤d
  · rw [full t h d late]
    simp [priorValue,late,Ledger.values,Ledger.sum,Compare.B.totals,Compare.B.advance,
      Compare.B.effect,history,start,payment,booking,Compare.B.push,pos,rem,Nat.min_eq_right fits,
      Nat.sub_eq_zero_of_le fits,amt,Nat.add_sub_cancel_left,Nat.add_comm]
  by_cases paid : t.cashDay≤d
  · simp [Life.visible,history,start,payment,booking,List.filter_cons,paid,late,
      show 1≤d by omega,priorValue,Ledger.values,Ledger.sum,Compare.B.totals,Compare.B.advance,
      Compare.B.effect,Compare.B.push,Nat.min_eq_right fits,Nat.sub_eq_zero_of_le fits,amt]
  by_cases born : 1≤d <;>
    simp [Life.visible,history,start,payment,booking,List.filter_cons,paid,late,born,
      priorValue,Ledger.values,Ledger.sum,Compare.B.totals,Compare.B.advance,Compare.B.effect]
end Dogma.Offset.Clock
