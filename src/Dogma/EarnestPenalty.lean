import Dogma.EarnestFunding


set_option autoImplicit false
namespace Dogma.Earnest.Preliminary
structure Fine where
  plan : Plan
  paper : Forfeit.Writing.Offer
  effective : Moment
  proof : Dogma.Evidence

def amountFor (x : File) (t : Moment) (s : Role) (a : Fine) : Option Nat :=
  let p := a.paper.tariff
  if a.plan==x.plan && x.start.through a.effective && a.effective.through t &&
    a.effective.through x.plan.last && penalty x t s a.paper a.proof==some .effective &&
    decide (0<p.fine) && p.dailyBps==0 && p.totalCap.all (fun u => decide (p.fine≤u))
  then some p.fine else none

theorem fine_iff (x t s a n) : amountFor x t s a=some n ↔
    a.plan=x.plan ∧ x.start.through a.effective=true ∧ a.effective.through t=true ∧
    a.effective.through x.plan.last=true ∧ agreed x t=true ∧
    Forfeit.Writing.samePaper a.paper=true ∧
    Forfeit.Writing.Valid a.paper (debt x.plan s) .missing ∧ a.proof=.yes ∧
    0<a.paper.tariff.fine ∧ a.paper.tariff.dailyBps=0 ∧
    (∀ u, a.paper.tariff.totalCap=some u → a.paper.tariff.fine≤u) ∧ a.paper.tariff.fine=n := by
  cases h : a.paper.tariff.totalCap <;> simp [amountFor,penalty_iff,h,Option.all,and_assoc]

theorem available {x t s a n} (h : amountFor x t s a=some n) :
    0<n ∧ (s,Action.conclude x.plan.sale) ∈ x.plan.promised ∧
      (Forfeit.Writing.clause a.paper (debt x.plan s) .missing).instrument.recognizes
        (debt x.plan s).key .contract=true := by
  obtain ⟨_,_,_,_,v,i,w,p,k,_,_,rfl⟩ := (fine_iff ..).mp h
  have z : main x t=some (debt x.plan .buyer,debt x.plan .seller) :=
    (promises ..).mpr ⟨v,rfl,rfl⟩
  exact ⟨k,(contents z _ _).mpr rfl,
    (carried ((penalty_iff ..).mpr ⟨v,i,w,p⟩)).1⟩

theorem clash {x t e z} (h : placed x .special e t=some z) :
    z.inPrice=0 ∧ status x .ordinary t=some .excluded ∧
    (∀ s c n,(s,Action.give (.money c) n) ∉ x.promise.plan.promised) ∧
    (∀ s,(s,Action.conclude x.promise.plan.sale) ∈ x.promise.plan.promised) := by
  obtain ⟨a,b,_,_,_,rfl⟩ := (functions ..).mp h
  have z : main x.promise t=some (debt x.promise.plan .buyer,debt x.promise.plan .seller) :=
    (promises ..).mpr ⟨a,rfl,rfl⟩
  exact ⟨rfl,(distinction x t a b).1,fun s c n => noTransfer z s (.money c) n,
    fun s => (contents z _ _).mpr rfl⟩
end Dogma.Earnest.Preliminary
