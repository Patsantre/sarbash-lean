import Dogma.GoodsAtOncePapers



set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.GoodsAtOnce.Papers
open HolderCoincidence Active

def checked (i : Input) (ds : List Document) :=
  verified ds && decide (i.r.x.cash ≠ []) &&
    (i.r.x.cash.all fun w => ds.any fun d => d.transfer==w) &&
    ds.all fun d => decide (d.transfer∈i.r.x.cash)

def Accounts (i : Input) (ds : List Document) :=
  Verified ds ∧ i.r.x.cash≠[] ∧
  ∀ w, w∈i.r.x.cash ↔ ∃ d∈ds,d.transfer=w

theorem checked_iff (i ds) : checked i ds=true ↔ Accounts i ds := by
  simp only [checked,Accounts,Bool.and_eq_true,verified_iff,List.all_eq_true,List.any_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨v,e,m,n⟩
    exact ⟨v,e,fun w => ⟨m w,fun ⟨d,b,k⟩ => k ▸ n d b⟩⟩
  rintro ⟨v,e,p⟩
  exact ⟨v,e,fun w => (p w).mp,fun d b => (p d.transfer).mpr ⟨d,b,rfl⟩⟩

def attach (i : Input) (ds : List Document) :=
  if checked i ds then run i else none

theorem attach_iff (i ds z) : attach i ds=some z ↔ Accounts i ds ∧
    Exact.Dated i.b ∧ Conditions i.review ∧ (∃ ys, Within (rows i.r) ys) ∧
    ∀ ys, Within (rows i.r) ys → OnOrder i ys z := by
  rw [attach,←allOrders,←checked_iff]
  cases checked i ds <;> simp

theorem oldSubmit {i : Input} {ds} (a : i.r.x.cash≠[]) (h : Matches i ds) :
    attach i ds = submit i ds := by
  have b := h.2.resolve_left a
  have c : Accounts i ds := ⟨h.1,a,fun w => by rw [b];exact events_iff h.1 w⟩
  have e : receive i ds=some i := (receive_iff ..).mpr ⟨h,by rw [←b];rfl⟩
  simp [attach,(checked_iff ..).mpr c,submit,e]

theorem anyOrder {ds us : List Document} (same : ∀ p,p∈ds ↔ p∈us) (i) :
    attach i ds=attach i us := by
  have h : checked i ds=checked i us := by
    apply Bool.eq_iff_iff.mpr
    simp only [checked_iff,Accounts,Verified,same]
  rw [attach,h,attach]

theorem duplicate {ds : List Document} {d u : Document}
    (v : Verified (ds ++ [u])) (m : d∈ds)
    (id : u.transfer.uid=d.transfer.uid) (i) : attach i (ds ++ [u])=attach i ds := by
  have ori : Verified ds := fun a b =>
    ⟨(v a (List.mem_append_of_mem_left _ b)).1,
      fun y k => (v a (List.mem_append_of_mem_left _ b)).2 y (List.mem_append_of_mem_left _ k)⟩
  have eq : Accounts i (ds ++ [u]) ↔ Accounts i ds := by
    simp only [Accounts,v,ori,true_and,← events_iff v,← events_iff ori,copy m u id]
  have c : checked i (ds ++ [u])=checked i ds := by
    apply Bool.eq_iff_iff.mpr
    rw [checked_iff,checked_iff,eq]
  rw [attach,c,attach]

theorem value {i ds z} (h : attach i ds=some z) :
    Exact.Fresh (rows i.r) ∧
    ∀ d∈ds,d.transfer ∈ i.r.x.cash ∧
      ∀ p∈ds,p.transfer.uid=d.transfer.uid → p.transfer=d.transfer := by
  obtain ⟨a,b,_⟩ := (attach_iff ..).mp h
  exact ⟨b.fresh,fun d m => ⟨(a.2.2 _).mpr ⟨d,m,rfl⟩,
    fun p n k => (a.1 p n).2 d m (.inr k)⟩⟩
end Dogma.Plural.GoodsAtOnce.Papers
