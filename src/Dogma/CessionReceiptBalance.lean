import Dogma.CessionReceipts
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Cession.Mail

def reduced : List ReceiptLine → Nat
  | [] => 0
  | x::xs => x.credited+reduced xs

def loose : List ReceiptLine → Nat
  | [] => 0
  | x::xs => x.unapplied+loose xs

theorem recordTotals (b s x a rs) (p : next b s x=some a) :
    s.toHolder+s.toOthers+reduced (recordEntry b s x rs)=a.toHolder+a.toOthers+reduced rs ∧
    s.ineffective+loose (recordEntry b s x rs)=a.ineffective+loose rs := by
  unfold next at p
  split at p
  · contradiction
  cases h : x.what with
  | pass m c g =>
    simp only [h] at p
    split at p
    · obtain ⟨_,_,_,rfl⟩ := (step_iff ..).mp p
      simp [recordEntry,h]
    contradiction
  | pay d =>
    simp only [h] at p
    split at p
    · contradiction
    cases p
    simp only [consume,recordEntry,h,reduced,loose,entry]
    split <;> omega

theorem detailTotals (b s xs z rs) (p : detail b s xs=some (z,rs)) :
    s.toHolder+s.toOthers+reduced rs=z.toHolder+z.toOthers ∧
    s.ineffective+loose rs=z.ineffective := by
  induction xs generalizing s rs with
  | nil => cases p;simp [reduced,loose]
  | cons x xs ih =>
    simp only [detail,bind,Option.bind_eq_some] at p
    obtain ⟨a,g,⟨q,r⟩,m,e⟩ := p
    cases e
    exact ⟨((recordTotals _ _ _ _ r g).1).trans (ih _ _ m).1,
      ((recordTotals _ _ _ _ r g).2).trans (ih _ _ m).2⟩

theorem completeMoney (r b t xs z rs) (h : (receipts r b t xs).2=some (z,rs)) :
    reduced rs+z.current.b.units=r.b.units ∧ loose rs=z.ineffective ∧
    reduced rs+loose rs=cash (xs.filter fun x => x.time.through t) := by
  obtain ⟨_,a,c,_⟩ := includesAll _ _ _ _ _ _ h
  simp only [receipts] at h
  split at h
  · have g := detailTotals _ _ _ _ _ h
    simp [beginAt] at g
    omega
  contradiction

end Dogma.Cession.Mail
