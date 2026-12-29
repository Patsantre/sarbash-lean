import Dogma.InterestRevision
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision

theorem actual (c : Case) (e) : e∈(window c).book.payments ↔
    e∈c.book.payments ∧ e.time.through c.asOf=true := List.mem_filter

theorem cutSum (b : Bond) (u t : Moment) (xs : List (Item Delivery)) :
    volume b t ((xs.filter fun e => e.time.through t).filter fun e => u.through e.time) =
    volume b t (xs.filter fun e => u.through e.time) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases a : e.time.through t <;> cases k : u.through e.time <;>
      simp [a,k,volume,ih]

theorem now (c p) : received (window c) p=received c p :=
  cutSum (full c p) p.loss.atTime c.asOf c.book.payments

theorem actualSum (b : Bond) (n : Nat) (t : Moment) (xs : List (Item Delivery)) :
    volume {b with units:=n} t xs=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [volume,volume,ih]
    rfl

theorem neverReset (c d xs f) (h : finalPaper c d xs=some f) :
    f.finding.proof.loss={d.finding.proof.loss with units:=f.finding.proof.loss.units} ∧
    f.finding.reason=d.finding.reason ∧
    received (window c) f.finding.proof=received c d.finding.proof := by
  have k := fixed _ _ _ _ ((selected ..).mp h).2.2.2
  rw [now]
  conv => lhs; lhs; rw [k]
  refine ⟨rfl,?_,?_⟩
  · rw [k]; rfl
  rw [k]
  exact actualSum (full c d.finding.proof) _ _ (receipt c d.finding.proof)

def assess (c u f y w d xs) := do
  let e ← finalPaper c d xs
  examine (window c) u f y w e.finding.proof e

theorem endValid (c d xs e) (k : Chain c d xs e) (ok : validPaper c d=true) :
    validPaper c e=true := by
  induction k with
  | keep => exact ok
  | step _ p b _ ih => exact ih ((Bool.and_eq_true ..).mpr ⟨p,(sameProof ..).mpr b⟩)

theorem singleLoss (c u f y w d xs i n a x) :
    assess c u f y w d xs=some (i,.allowed n a x) ↔
      ∃ e, finalPaper c d xs=some e ∧
      basis u e.finding=.yes ∧ bill .quotation (current (window c)) u f y w=some i ∧
      n=e.finding.proof.loss.units-i ∧ a=min (received c d.finding.proof) n ∧
      x=n-received c d.finding.proof := by
  simp only [assess,bind,Option.bind_eq_some]
  apply exists_congr
  intro e
  apply and_congr_right
  intro h
  have ok : validPaper (window c) e=true := by
    obtain ⟨_,m,p,k⟩ := (selected ..).mp h
    exact endValid _ _ _ _ k ((Bool.and_eq_true ..).mpr ⟨m,(sameProof ..).mpr p⟩)
  have k := (Bool.and_eq_true ..).mp ok
  have b : received (current (window c)) e.finding.proof=received c d.finding.proof :=
    (neverReset _ _ _ _ h).2.2
  simp only [examine,check,show matchesCase (current (window c)) e=true from k.1,
    if_true,review,rule,k.2]
  cases r : basis u e.finding <;> cases q : bill .quotation (current (window c)) u f y w <;>
    simp [r,q,remainder,b,and_assoc]
  omega

theorem dueOnce (c u f y w d xs i n a x)
    (h : assess c u f y w d xs=some (i,.allowed n a x)) :
    ∃ e, finalPaper c d xs=some e ∧ i+a+x=max i e.finding.proof.loss.units ∧
      n=a+x ∧ (0<x ↔ i+received c d.finding.proof<e.finding.proof.loss.units) := by
  obtain ⟨e,k,_,_,p,q,g⟩ := (singleLoss ..).mp h
  exact ⟨e,k,by omega,by omega,by omega⟩

theorem sameRecord (c r : Case) (u f y w d xs) (cash : window c=window r) :
    assess c u f y w d xs=assess r u f y w d xs := by
  have t : c.asOf=r.asOf := by simpa [window] using congrArg Case.asOf cash
  have eq : visible c xs=visible r xs := by simp [visible,t]
  simp only [assess,finalPaper,eq,cash]

end Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision
