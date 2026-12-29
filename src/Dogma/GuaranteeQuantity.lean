import Dogma.GuaranteeCounterDay


set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Counter.Day.Quantity
inductive View where | contract | share | exact deriving DecidableEq
def target (w : View) (x : File) (s : Cession.Share) :=
  if w=.share then {x.pact with quantity:=s.acquired.b.units} else x.pact
def approved (w : View) (x : File) (s : Cession.Share) (xs : List Approval) :=
  {x with consents:=(xs.filter (fun (a : Approval) => a.agreed==target w x s)).map Approval.reply}
theorem reply (w x s xs a) :
    a ∈ (approved w x s xs).consents ↔ ∃ k ∈ xs, k.agreed=target w x s ∧ k.reply=a := by
  simp [approved,List.mem_map,List.mem_filter,and_assoc]

theorem size (x c s) (h : entryAt x c=some s) :
    s.acquired.b.units=min x.own.b.units x.pact.quantity := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := (entry_iff ..).mp h
  have k := (Cession.split_iff ..).mpr p
  rw [←k]
  rfl

def check (w : View) (v : Read) (x : File) (xs : List Approval) (c : Moment) (r : Rule) := do
  let s ← entryAt x c
  if (w≠.exact ∨ x.pact.quantity=s.acquired.b.units) ∧
    x.notice.what.received=some (moment x) ∧ x.notice.time.through (moment x)=true ∧
    (moment x).through c=true ∧ remains x r=true
  then settled v (approved w x s xs) c s
  else none

theorem iff_case (w v x xs c r z) : check w v x xs c r=some z ↔ ∃ s,
    entryAt x c=some s ∧ (w≠.exact ∨ x.pact.quantity=s.acquired.b.units) ∧
    x.notice.what.received=some (moment x) ∧ x.notice.time.through (moment x)=true ∧
    (moment x).through c=true ∧ remains x r=true ∧
    settled v (approved w x s xs) c s=some z := by
  cases h : entryAt x c with
  | none => simp [check,h]
  | some s =>
    simp [check,h,Option.bind]
    split <;> simp_all [and_assoc]

theorem faithful (v x xs c r) :
    check .contract v x xs c r=decideAt v x xs c r := by
  unfold check decideAt result
  have k : entryAt (file x xs) c=entryAt x c := rfl
  rw [k]
  cases entryAt x c <;> simp [Option.bind,approved,target,file]

theorem limited (v x xs c r z) (h : check .exact v x xs c r=some z) :
    x.pact.quantity≤x.own.b.units := by
  obtain ⟨s,p,j,_⟩ := (iff_case ..).mp h
  rw [size x c s p] at j
  exact Nat.le_trans (Nat.le_of_eq (j.resolve_left (by simp))) (Nat.min_le_left ..)
end Dogma.Guarantee.Autonomy.Counter.Day.Quantity
