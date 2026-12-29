import Dogma.LossSeveralAmount



set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Plural.BurdenSeveral.Finding
open External.Schedule ShareBack Fraction Insolvent
open Expense (duty names)
open LossFinding (Distribution)

def pack (z : Sheet) : LossFinding.Division := ⟨z.gone,z.increment,z.each⟩
def asked (a : Dossier) := request a.r a.endOf.openFor a.endOf.closing.when a.cut

theorem sameSplit {m} {a : Dossier} {s z y}
    (h : divide m a.r a.endOf.openFor a.endOf.closing.when a.cut s = some z)
    (o : Portions.splitLoss a = some y) : z=pack y := by
  obtain ⟨g,d⟩ := (divide_iff ..).mp h
  have n := (Portions.expense o).2.1
  have b := ((Portions.split_iff ..).mp o).2
  have e : LossFinding.returned (asked a) = returned a :=
    sameReceipts g.basis _ _ _
  apply LossFinding.determined d
  change Distribution (asked a) (pack y)
  refine ⟨b.lossCount,?_,?_,b.spread,b.count,?_⟩
  · change y.gone.total + LossFinding.returned (asked a) * (names a.r).length = _
    rw [e,← b.lossCount]
    exact b.loss
  · change y.increment.count = (names a.r).length * y.each.count
    rw [← b.lossCount,n]
    exact b.fraction
  · rw [e]
    exact b.total

theorem extResult {x y : Option Ratio} (h : ∀ q, x=some q ↔ y=some q) : x=y := by
  cases x with
  | some q => exact ((h q).mp rfl).symm
  | none => cases y with
    | none => rfl
    | some q => exact (h q).mpr rfl

theorem sameClaim {m} {a : Dossier} {s z y}
    (h : divide m a.r a.endOf.openFor a.endOf.closing.when a.cut s = some z)
    (o : Portions.splitLoss a = some y) (j : Person) :
    claim m a.r a.endOf.openFor a.endOf.closing.when a.cut s j = Portions.collect a j := by
  have g := ((divide_iff ..).mp h).1
  have b := ((Portions.split_iff ..).mp o).2
  have v : LossFinding.prior (request a.r a.endOf.openFor a.endOf.closing.when a.cut) j =
      prior a j := sameReceipts g.basis _ _ _
  have w : LossFinding.back (request a.r a.endOf.openFor a.endOf.closing.when a.cut) j =
      back a j := sameReceipts g.basis _ _ _
  apply extResult
  intro q
  rw [claim_iff h,Portions.net_iff o,sameSplit h o,v,w,b.people,List.mem_filter,
    bne_iff_ne,b.original]
  exact ⟨fun ⟨i,l,p,d,e,f,k⟩ => ⟨⟨i,p⟩,l,d,f,k,e⟩,
         fun ⟨⟨i,p⟩,l,d,f,k,e⟩ => ⟨i,l,p,d,e,f,k⟩⟩

theorem old {m r p t u s z y} (h : divide m r p t u s = some z)
    (q : LossFinding.divide m (request r p t u) s = some y) : z = y :=
  LossFinding.determined ((divide_iff ..).mp h).2 ((LossFinding.divide_iff ..).mp q).2

theorem oldClaim {m r p t u s z y} (h : divide m r p t u s = some z)
    (q : LossFinding.divide m (request r p t u) s = some y) (j : Person) :
    claim m r p t u s j = LossFinding.claim m (request r p t u) s j := by
  have b := ((LossFinding.divide_iff ..).mp q).1
  have d := ((divide_iff ..).mp h).2
  apply extResult
  intro w
  rw [claim_iff h,LossFinding.claim_iff]
  constructor
  · rintro ⟨i,l,ne,pay,c,f,k⟩
    refine ⟨⟨b,i,l,ne,pay⟩,c.symm ▸ d.remaining,f,?_⟩
    rw [c,k,d.conservation]
  rintro ⟨a,c,f,k⟩
  have e := Nat.add_right_cancel (c.trans d.remaining.symm)
  rw [e,← d.conservation] at k
  exact ⟨a.member,a.other,a.remaining,a.priorBound,e,f,Nat.add_right_cancel k⟩

end Dogma.Plural.BurdenSeveral.Finding
