import Dogma.SeparateCallPlans

set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.SeparateActs.Call
open Offset Several



theorem row (w v i cash net left gate m x z) :
    (∃ s, openAt w i = some (gate,s) ∧
      let r := report v i gate s
      r.cash=cash ∧ r.net=net ∧ r.left=left ∧ r.available=m ∧
      r.unpaidPart.has x ∧ min i.file.docket.relation.bound (access v x r.available)=z) ↔
    ∃ s, Admitted w i gate s ∧ s.money i.file.main.b.key = cash ∧ s.offset i.file.main.b.key = net ∧
      left + (cash+net) = i.file.main.b.units ∧ (Plan i s m ∧ ∀ q, Plan i s q → q ≤ m) ∧
      Remaining i.file gate s x ∧ min i.file.docket.relation.bound (access v x m) = z := by
  simp only [openAt_iff,report,output,← greatest]
  apply exists_congr
  intro u
  apply and_congr_right
  intro b
  rw [unpaid_iff _ _ _ _ (boundsOf b).1 (boundsOf b).2]
  have eq := (paid b).1
  unfold used Register.used at eq
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,a,c⟩
    exact ⟨rfl,rfl,eq,rfl,a,c⟩
  · rintro ⟨rfl,rfl,l,rfl,a,c⟩
    exact ⟨rfl,rfl,Nat.add_right_cancel (eq.trans l.symm),rfl,a,c⟩

def amended (i : Input) (key : Key) (c : Clause) : Input :=
  {i with clause:=fun a => if a=key then c else i.clause a}

def options (w : Called.Calendar) (v : Means.Reading) (i : Input) (key : Key)
    (terms : List Clause) :=
  terms.map fun c => (c,verdict w v (amended i key c))

theorem scenarios (w v i k cs c a) :
    (∃ e, (c,some e) ∈ options w v i k cs ∧ e.allows a=true) ↔
    c ∈ cs ∧ ∃ n s x, Admitted w (amended i k c) n s ∧ Remaining i.file n s x ∧
      (a=true ↔ Allowed v (amended i k c) s x i.file.demand.what.amount) := by
  have same (e) : (c,some e) ∈ options w v i k cs ↔
      c ∈ cs ∧ verdict w v (amended i k c) = some e := by
    simp [options]
    constructor
    · rintro ⟨d,y,rfl,j⟩
      exact ⟨y,j⟩
    · rintro ⟨y,j⟩
      exact ⟨_,y,rfl,j⟩
  simp only [same,and_assoc,exists_and_left,decided]
  rfl

theorem gap (w v i k cs c) :
    (c,none) ∈ options w v i k cs ↔
      c ∈ cs ∧ ¬∃ n s, Admitted w (amended i k c) n s := by
  have h (j) : verdict w v j = none ↔ ¬∃ n s, Admitted w j n s := by
    simp only [←openAt_iff,verdict,checkAt]
    cases u : openAt w j with
    | none => simp
    | some z => cases z; simp
  simp [options,h]
  constructor
  · rintro ⟨d,y,rfl,j⟩
    exact ⟨y,j⟩
  · rintro ⟨y,j⟩
    exact ⟨_,y,rfl,j⟩

theorem before (w v i r) (ok : checkAt w v i = some r)
    (h : ¬Called.Reached w i.file.docket i.file.time) :
    r.gate=0 ∧ ∀ z, r.limits.allows z=true → z=0 := by
  obtain ⟨n,s,b,rfl⟩ := (entry ..).mp ok
  have zero : n=0 := Nat.eq_zero_of_not_pos (fun p => h (Called.onTime b.heard p).1)
  refine ⟨zero,fun z a => ?_⟩
  apply (noOpen w v i n s b _ z).mp a
  rw [plan_iff,zero]
  simp
end Dogma.Secondary.Means.Instant.SeparateActs.Call
