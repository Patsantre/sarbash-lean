import Dogma.ThirdSlice

set_option autoImplicit false
namespace Dogma.Deposit.Third.Slice
open Foreign (Tender)

def matchesEntry (f : File) (t : Tender) (d : Contribution) :=
  d.accepted && d.forWhom==f.debt.creditor && d.receipt.time==f.date &&
    d.receipt.uid != t.frame.proposal.uid &&
    (Actor.opened t.frame).all (fun z => z.uid != d.receipt.uid) &&
    (destination f t).direct d.receipt && d.receipt.what.units==t.frame.proposal.what.units

def Received (f : File) (t : Tender) (d : Contribution) :=
  d.accepted=true ∧ d.forWhom=f.debt.creditor ∧ d.receipt.time=f.date ∧
    d.receipt.uid≠t.frame.proposal.uid ∧
    (∀ z ∈ Actor.opened t.frame, z.uid≠d.receipt.uid) ∧
    Qualifies (destination f t) d.receipt ∧ d.receipt.what.units=t.frame.proposal.what.units

theorem received_iff (f t d) : matchesEntry f t d=true ↔ Received f t d := by
  simp [matchesEntry,Received,direct_iff,List.all_eq_true,and_assoc]

def amount (v f t d) (cut : Moment) :=
  if enter v f t && matchesEntry f t d && d.receipt.time.through cut
  then d.receipt.what.units else 0

theorem effective (v f t d cut n) : (amount v f t d cut=n ∧ 0<n) ↔
    Eligible v f t ∧ Received f t d ∧ d.receipt.time.through cut=true ∧
      d.receipt.what.units=n := by
  unfold amount
  split <;> rename_i j <;> simp only [Bool.and_eq_true,enter_iff,received_iff] at j
  ·
    have pos := j.1.2.2.2.2.2.2.1.2.2.2
    exact ⟨fun h => ⟨j.1.1,j.1.2,j.2,h.1⟩,fun h => ⟨h.2.2.2,h.2.2.2 ▸ pos⟩⟩
  · exact ⟨fun h => False.elim (Nat.lt_irrefl _ (h.1.symm ▸ h.2)),
      fun h => False.elim (j ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩)⟩

theorem cap (v f t d cut) : amount v f t d cut ≤ f.debt.units := by
  unfold amount
  split
  · next w =>
    simp only [Bool.and_eq_true] at w
    have j := (received_iff ..).mp w.1.2
    rw [j.2.2.2.2.2.2]; exact (range w.1.1).2
  · exact Nat.zero_le _

theorem oldAmount (v f t d cut) (all : t.frame.proposal.what.units=t.frame.principal.units) :
    amount v f t d cut=credit v f t d cut := by
  have e : right v f t=enter v f t := by rw [Bool.eq_iff_iff,old];simp [all]
  rw [credit,e,amount]
  cases h : enter v f t
  · rfl
  · have q := ((enter_iff ..).mp h).1
    have a : t.frame.proposal.what.units=f.debt.units := by rw [q,all]
    have sameReceipt : matchesEntry f t d=receives f t d := by simp [matchesEntry,receives,a]
    rw [←sameReceipt]
    cases g : matchesEntry f t d
    · rfl
    · rw [((received_iff ..).mp g).2.2.2.2.2.2,a]




structure Summary where
  bases : List (Foreign.Reason × Kind)
  credited : Nat
  left : Nat
  deriving Repr, DecidableEq

def report (v : Foreign.Reading) (f : File) (t : Tender) (ds : List Contribution) (cut : Moment) : Option Summary :=
  match ds with
  | [] => some ⟨reasons v f t,0,f.debt.units⟩
  | [d] =>
    let n := amount v f t d cut
    some ⟨reasons v f t,n,f.debt.units-n⟩
  | _ => none

theorem recorded {v f t ds cut z} (ok : report v f t ds cut=some z) :
    z.credited+z.left=f.debt.units ∧
    (∀ c k, (c,k) ∈ z.bases ↔ Eligible v f t ∧ Foreign.Cause v t c ∧ Reason f.context k) ∧
    (0<z.credited ↔ ∃ d, ds=[d] ∧ Eligible v f t ∧ Received f t d ∧
      d.receipt.time.through cut=true ∧ d.receipt.what.units=z.credited) := by
  cases ds with
  | nil =>
    cases ok
    simp [reason_iff]
  | cons d tail =>
    cases tail with
    | cons => cases ok
    | nil =>
      cases ok
      refine ⟨Nat.add_sub_of_le (cap ..),reason_iff v f t,?_⟩
      simp only [List.cons.injEq,and_true,exists_eq_left']
      simpa using (effective v f t d cut (amount v f t d cut))

theorem one (v f t a b rest cut) :
    report v f t (a::b::rest) cut=none := rfl

end Dogma.Deposit.Third.Slice
