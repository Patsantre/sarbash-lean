import Dogma.EarnestReturn



set_option autoImplicit false
namespace Dogma.Earnest.Restore
open Bargain

def duty (x : Case) (e : Ending) : Bond :=
  ⟨e.id,x.folder.sale.id,e.id,.statute,x.folder.payment.recipient,x.folder.payment.payer,
    .doAct,.money x.offer.currency,tender x e.atTime⟩
def right (x : Case) (e : Ending) (t d : Moment) (r : Reach) (v : Syntax) :=
  if answer x e t d r v=some .refund ∧ e.id≠x.goods ∧ e.id≠x.price
    then some (duty x e) else none

theorem award (x e t d r v b) :
    right x e t d r v=some b ↔
      answer x e t d r v=some .refund ∧ e.id≠x.goods ∧ e.id≠x.price ∧ b=duty x e := by
  unfold right
  split
  · rename_i g
    exact ⟨fun h => ⟨g.1,g.2.1,g.2.2,(Option.some.inj h).symm⟩,
      fun h => congrArg some h.2.2.2.symm⟩
  · rename_i g
    exact ⟨by simp,fun h => False.elim (g ⟨h.1,h.2.1,h.2.2.1⟩)⟩

theorem parties {x e t d r v b} (h : right x e t d r v=some b) :
    0<b.units ∧ b.units=x.folder.payment.sum ∧ b.deal=x.folder.payment.contract ∧
    Owes b x.folder.sale.seller x.folder.sale.buyer .doAct (.money x.offer.currency)
      x.folder.payment.sum ∧ b.creditor≠b.debtor ∧
    Received (exchange x).second e.atTime [Bargain.paid x] b.units := by
  obtain ⟨j,_,_,rfl⟩ := (award ..).mp h
  have h := ((restore ..).mp j).1
  simp only [prepared,Bool.and_eq_true] at h
  have m := h.1.1.1.1.1.1
  have p : 0<tender x e.atTime := ((Paper.earnest ..).mp ((supports_iff ..).mp m.2)).2.1
  obtain ⟨a,c,k,_,_,g,n⟩ := (Earnest.paid _ _ _ _ p).mp rfl
  exact ⟨p,n.symm,a,by simp [Owes,duty,c,k,n],by simp [duty,c,k,g],
    posted _ _ _ ((assent_iff ..).mp m.1).1 rfl p⟩

abbrev Events := List (Item Delivery)
def trace (x : Case) (t : Moment) (ys : Events) :=
  Bargain.paid x :: (x.log.filter (fun y => y.time.through t) ++ ys)

def balance (x : Case) (e : Ending) (t d : Moment) (r : Reach) (v : Syntax) (xs : Events) := do
  let b ← right x e t d r v
  let es := xs.filter (fun (a : Item Delivery) => a.time.through t)
  let n := volume b t es
  if Trace.ordered (trace x t es) &&
      es.all (fun a => e.atTime.earlier a.time && b.direct a) && decide (n≤b.units)
    then some (b,n,b.units-n) else none

theorem paidBack (x e t d r v xs b n m) :
    balance x e t d r v xs=some (b,n,m) ↔
      right x e t d r v=some b ∧
      let es := xs.filter (fun (a : Item Delivery) => a.time.through t)
      Trace.Admissible (trace x t es) ∧
      (∀ a ∈ es, e.atTime.earlier a.time=true ∧ Qualifies b a) ∧
      Received b t es n ∧ n+m=b.units := by
  simp only [balance,← received_iff]
  cases j : right x e t d r v with
  | none => simp
  | some w =>
    by_cases k : w=b
    · subst w
      simp [Trace.ordered_iff,direct_iff,and_assoc]
      intro _ _; omega
    · simp [k]

theorem single {x e t d r v xs b n m} (h : balance x e t d r v xs=some (b,n,m)) :
    n+m=x.folder.payment.sum ∧ n≤x.folder.payment.sum ∧
    ∀ a, answer x e t d r v≠some (.responsible a) := by
  obtain ⟨a,_,_,_,g⟩ := (paidBack ..).mp h
  have k := (parties a).2.1
  exact ⟨g.trans k,by omega,exclusive x e t d r v⟩
end Dogma.Earnest.Restore
