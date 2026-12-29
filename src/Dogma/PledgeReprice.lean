import Dogma.PledgeLedger
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File
namespace Defense

def value (face nominal cash : Nat) :=
  min nominal (cash-(face-nominal))

theorem fair (face nominal cash) (h : nominal≤face) :
    let senior := min cash (face-nominal)
    senior+value face nominal cash=min cash face ∧
    value face nominal cash≤nominal ∧
    (0<value face nominal cash ↔ face-nominal<cash ∧ 0<nominal) := by
  dsimp [value];omega

theorem allocation (v) (z : Result) (g : Scope) (n) (a : Sale) (whole : g.maximum=z.held+z.successor.units)
    (ok : Covered z g a.interest) (possible : Feasible v z n a) :
    a.toNew=value g.maximum z.successor.units n := by
  obtain ⟨x,y,_⟩ := fullCover _ _ _ ((extent_iff ..).mpr ok) whole
  have eq := congrArg Sale.toNew ((distribution ..).mpr possible).symm
  rw [eq,distribute,value,x,y,whole]
  dsimp only
  split <;> omega

def lost (i : Input) (l : Lost.Reading) (face nominal : Nat) :=
  if Lost.right l i.facts then value face nominal i.facts.old.netSaleProceeds else 0


theorem full (w l i v y)
    (h : y ∈ Damage.compare w l i v)
    (whole : i.old.maximum=i.file.payment.primary.b.units)
    (gone : i.facts.event=.ended) :
    y.reduction=lost i l i.file.payment.primary.b.units (Inheritance.cap i.file) ∧
    y.payable=Inheritance.cap i.file-y.reduction := by
  obtain ⟨⟨z,⟨h1,_,loss⟩,title,_,_,_,cover,possible,_,now,_⟩,_,q,r,s⟩ :=
    (compare_iff ..).mp h
  have atZero := loss.2.2
  rw [gone] at atZero
  have zero : i.facts.now.netSaleProceeds=0 := atZero.2
  have sums := now.2.2.1
  have after : y.after.toNew=0 := by rw [zero] at sums; omega
  have cap := ((ordinary ..).mp h1).2.2.2.2
  obtain ⟨p,k,_⟩ := Inheritance.bounds _ _ title
  have before := allocation _ _ _ _ _ (whole.trans k.symm) cover possible
  rw [whole,p,←cap] at before
  refine ⟨?_,s.trans (by rw [cap])⟩
  rw [r,after,Nat.sub_zero,q,before,lost]

structure Pair where
  nominal : Nat
  atLoss : Nat
  atCall : Nat
  deriving Repr, DecidableEq

def quotations (i : Input) (l : Lost.Reading) (balance n : Nat) : Pair :=
  let first := lost i l i.file.payment.primary.b.units (Inheritance.cap i.file)
  let last := lost i l balance n
  ⟨n,n-first,n-last⟩

theorem ceilings (i l balance n) :
    let r := quotations i l balance n
    r.atLoss≤n ∧ r.atCall≤n ∧
    (Lost.right l i.facts=false → r.atCall=n ∧ r.atLoss=n) := by
  dsimp only [quotations]
  refine ⟨Nat.sub_le ..,Nat.sub_le ..,fun e => ?_⟩
  simp [lost,e]

theorem sameBasis (w l i v y)
    (h : y ∈ Damage.compare w l i v)
    (whole : i.old.maximum=i.file.payment.primary.b.units)
    (gone : i.facts.event=.ended) :
    quotations i l i.file.payment.primary.b.units (Inheritance.cap i.file)=
      ⟨Inheritance.cap i.file,y.payable,y.payable⟩ := by
  obtain ⟨a,b⟩ := full _ _ _ _ _ h whole gone
  simp [quotations,b,a]

end Defense
end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
