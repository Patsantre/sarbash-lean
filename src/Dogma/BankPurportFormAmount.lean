import Dogma.BankPurportFormRule



set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport.Form
open Obligations.IndependentGuarantee Issuance Issuance.Sole.Accessory



def face (x : Facts) : Option Nat :=
  match Intake.inspect (substitute x.paper.text) (Intake.chronology x.sent silent x.asOf) x.asOf with
  | .nominal n => if 0 < n then some n else none
  | _ => none

theorem face_iff {m : Medium} {x : Facts} (h : MatchesIssue m x) (n : Nat) :
    face x = some n ↔ Priced x n := by
  unfold face Priced
  rw [h.2.2.1, price_same m x.sent x.asOf (exact_medium h).2.1]
  cases Intake.inspect (Intake.original x.sent) (Intake.chronology x.sent silent x.asOf) x.asOf <;>
    simp
  rintro rfl
  rfl



def evaluate (m : Medium) (r : Reading) (x : Facts) (l : Loan) : Option (Nat × Nat) :=
  if qualify m r x == some true && valid (asSale x l true) then
    (face x).map fun n =>
      (n, Personal.Routes.seek .regular .notRequested .firstOnly 0
        (Dogma.balance l.main x.asOf l.cash).openAmount n)
  else none

theorem evaluate_iff (m : Medium) (r : Reading) (x : Facts) (l : Loan) (n k : Nat) :
    evaluate m r x l = some (n,k) ↔
      Justified m r x ∧ Priced x n ∧ Linked x l ∧
        ∃ v, Received l.main x.asOf l.cash v ∧ min n (l.main.units - v) = k := by
  have gate : (qualify m r x == some true && valid (asSale x l true)) = true ↔
      Justified m r x ∧ Linked x l := by
    simp only [Bool.and_eq_true, beq_iff_eq, (qualify_iff ..).1, linked_iff]
  unfold evaluate
  split
  · rename_i a
    have a := gate.mp a
    have f := face_iff a.1.1.1.1.1 n
    simp only [a.1, a.2, true_and, ← f, ← received_iff, exists_eq_left]
    cases face x <;> simp [Personal.Routes.seek, Personal.Routes.met, Personal.Routes.mode,
      Obligations.Surety.Route.ready, Dogma.balance, settle]
    rintro rfl
    rfl
  · rename_i missing
    exact iff_of_false (by simp) (fun h => missing (gate.mpr ⟨h.1,h.2.2.1⟩))

theorem no_result_iff (m : Medium) (r : Reading) (x : Facts) (l : Loan) :
    evaluate m r x l = none ↔ ¬ (Justified m r x ∧ (∃ n, Priced x n) ∧ Linked x l) := by
  have existsResult : (∃ n k, evaluate m r x l = some (n,k)) ↔
      Justified m r x ∧ (∃ n, Priced x n) ∧ Linked x l := by
    simp only [evaluate_iff, ← received_iff, exists_eq_left]
    exact ⟨fun ⟨n,_,j,f,d,_⟩ => ⟨j,⟨n,f⟩,d⟩, fun ⟨j,⟨n,f⟩,d⟩ => ⟨n,_,j,f,d,_,rfl,rfl⟩⟩
  rw [← existsResult]
  cases evaluate m r x l with
  | none => simp
  | some p => cases p; simp


theorem protection {m : Medium} {r : Reading} {x : Facts} {l : Loan} {n k : Nat}
    (h : evaluate m r x l = some (n,k)) :
    let paid := volume l.main x.asOf l.cash
    x.paper.text.review = .ok (.suretyRules x.paper.text) ∧
    k ≤ n ∧ k ≤ l.main.units - paid ∧
    (k < n ↔ l.main.units < paid + n) ∧ (k = 0 ↔ l.main.units ≤ paid) ∧
    ∀ a, 0 < a → (a ≤ k ↔ a ≤ n ∧ paid + a ≤ l.main.units) := by
  obtain ⟨j,⟨pos,_⟩,_,v,hv,e⟩ := (evaluate_iff ..).mp h
  dsimp only
  rw [(received_iff ..).mpr hv]
  exact ⟨issued_review j.1.1.1,by omega,by omega,by omega,by omega,by intros; omega⟩

private theorem pair_ext {a b : Option (Nat × Nat)}
    (h : ∀ n k, a = some (n,k) ↔ b = some (n,k)) : a = b := by
  cases a with
  | some p => exact ((h p.1 p.2).mp rfl).symm
  | none =>
    cases e : b with
    | none => rfl
    | some p => exact (h p.1 p.2).mpr e

theorem paper_evaluate (r : Reading) (x : Facts) (l : Loan) :
    evaluate .paper r x l = BankPurport.evaluate r x l := by
  apply pair_ext
  intro n k
  rw [evaluate_iff, BankPurport.evaluate_iff, ← (qualify_iff ..).1, ← justified_iff, paper_qualify]



theorem outside (m : Medium) (r : Reading) (x : Facts) (l : Loan) (h : ¬ InScope m x) :
    infer m r x = .outside ∧ qualify m r x = none ∧ evaluate m r x l = none := by
  have i := (infer_iff m r x .outside).mpr h
  have q : qualify m r x = none := by simp [qualify, proposal, i]
  exact ⟨i,q,by simp [evaluate,q]⟩



theorem legacy_gap (r : Reading) (x : Facts) (l : Loan)
    (e : x.paper.text.writing.medium = .electronic) :
    BankPurport.infer r x = .outside ∧ BankPurport.qualify r x = none ∧
    BankPurport.evaluate r x l = none := by
  rw [← paper_infer, ← paper_qualify, ← paper_evaluate]
  apply outside
  intro h
  have bad := (exact_medium h.1.1).1.symm.trans e
  cases bad



theorem case_iff (m : Medium) (r : Reading) (x : Facts) (l : Loan) (n k : Nat)
    (principal : l.main.units = 120) (price : Priced x 80) (link : Linked x l)
    (payment : Received l.main x.asOf l.cash 41) :
    evaluate m r x l = some (n,k) ↔ Justified m r x ∧ n = 80 ∧ k = 79 := by
  rw [evaluate_iff]
  constructor
  · rintro ⟨j,f,_,v,paid,cap⟩
    have a : n = 80 := by
      have e := f.2.symm.trans price.2
      injection e
    have b : v = 41 := ((received_iff ..).mpr paid).symm.trans ((received_iff ..).mpr payment)
    exact ⟨j,a,by omega⟩
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨j,price,link,41,payment,by rw [principal]; rfl⟩



theorem change_interest {m : Medium} {r : Reading} {x : Facts} {l : Loan} {n k : Nat}
    (ok : evaluate m r x l = some (n,k)) (i : Evidence) :
    let y := {x with creditor := i}
    y.paper.text.review = .ok (.suretyRules y.paper.text) ∧
    infer m r y = infer m r x ∧ face y = some n ∧ qualify m r y = interest i ∧
    evaluate m r y l = (if interest i == some true then some (n,k) else none) := by
  obtain ⟨j,f,linked,_⟩ := (evaluate_iff ..).mp ok
  have a := j.1.1.1
  have p := (proposal_iff ..).1.mpr j.1
  have q (v : Evidence) : qualify m r {x with creditor := v} = interest v := by
    rw [by_interest]
    change (proposal x (infer m r x)).bind (fun b => (interest v).map fun t => b && t) = interest v
    rw [p]
    cases v <;> rfl
  refine ⟨issued_review a,rfl,(face_iff a.1 n).mpr f,q i,?_⟩
  dsimp only
  rw [evaluate, q i]
  have success := (qualify_iff ..).1.mpr j
  have validLoan := (linked_iff x l true).mpr linked
  simp only [evaluate,success,validLoan,beq_self_eq_true,Bool.and_true,if_true] at ok
  change (if interest i == some true && valid (asSale x l true) then
    (face x).map _ else none) = _
  simp only [validLoan, Bool.and_true, ok]



theorem disputed {m : Medium} {x : Facts} (r : Reading) (l : Loan)
    (s : InScope m x) (yes : Supports x) (no : Rebuts x) :
    x.paper.text.review = .ok (.suretyRules x.paper.text) ∧
    infer m r x = .disputed ∧ qualify m r x = none ∧ evaluate m r x l = none := by
  have h := (infer_iff m r x .disputed).mpr ⟨s,yes,no⟩
  have q : qualify m r x = none := by simp [qualify,proposal,h]
  exact ⟨issued_review s.1,h,q,by simp [evaluate,q]⟩



structure Answer where
  referral : Bool
  authentication : Certificate.Outcome
  matchesDispatch : Bool
  soleDefect : Bool
  freedom : Evidence
  purpose : Conclusion
  exclusive : Bool
  creditor : Evidence
  presumedOrProved : Option Bool
  justification : Option Bool
  exposure : Option (Nat × Nat)
  deriving DecidableEq, Repr

def review (m : Medium) (r : Reading) (x : Facts) (l : Loan) : Answer :=
  ⟨refers x, certificate x, matchesIssue m x, issued m x, x.free, infer m r x,
   seen x .independentOnly, x.creditor, interest x.creditor, qualify m r x, evaluate m r x l⟩




theorem same_answer {m u : Medium} {x y : Facts} (r : Reading) (l : Loan)
    (a : Issued m x) (b : Issued u y)
    (act : x.sent = y.sent) (cut : x.asOf = y.asOf)
    (will : x.free = y.free) (benefit : x.creditor = y.creditor)
    (marks : ∀ z, Seen x z ↔ Seen y z) :
    review m r x l = review u r y l := by
  have mark (z : Mark) : seen x z = seen y z :=
    Bool.eq_iff_iff.mpr ((seen_iff ..).trans ((marks z).trans (seen_iff ..).symm))
  have ca : certificate x = .accepted := (Certificate.verified_iff ..).mpr a.1.1
  have cb : certificate y = .accepted := (Certificate.verified_iff ..).mpr b.1.1
  have ia := (issued_iff ..).mpr a
  have ib := (issued_iff ..).mpr b
  have i : infer m r x = infer u r y := by simp only [infer,ia,ib,will,mark]
  have q : qualify m r x = qualify u r y := by
    rw [by_interest,by_interest,i,benefit]
    simp only [proposal,mark]
  have amount : evaluate m r x l = evaluate u r y l := by
    apply pair_ext
    intro n k
    simp only [evaluate_iff, ← (qualify_iff ..).1, q, Linked, Priced, act, cut]
  simp only [review, (refers_iff ..).mpr a.2.1, (refers_iff ..).mpr b.2.1, ca, cb,
    (matchesIssue_iff ..).mpr a.1, (matchesIssue_iff ..).mpr b.1, ia, ib, will, i, mark,
    benefit, q, amount]

end Dogma.Guarantee.BankPurport.Form
