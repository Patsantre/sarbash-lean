import EqDN
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.PluralObligation
open Obligations.PluralObligation.Recourse (betweenTwo initialExcess afterFullPayment)
set_option maxHeartbeats 500000

def pair : Parties Nat 2 where
  member i := if i.val = 1 then 3 else 2
  multiple := by decide
  opposite := 1
  distinct := by intro i j; dsimp only; split <;> split <;> omega
  outside := by intro i; dsimp only; split <;> decide

def division (n own : Nat) (valid : own ≤ n) : Division 2 n :=
  ⟨fun i => if i.val = 1 then own else n-own,by change n-own+(own+0) = n; omega⟩

theorem oldShare (n x own r : Nat) (le : x ≤ n) (valid : own ≤ n) :
    initialExcess (booked n x).account (division n own valid) 1 = x-own ∧
    betweenTwo (booked n x).account (division n own valid) pair id 1 0 r =
      duty 2 3 (x-own-r) ∧
    afterFullPayment (booked n x).account (division n own valid) pair id 1 0 .ordinary r =
      if x = n then .ok (duty 2 3 (n-own-r))
      else .error "Требуется полное исполнение одним должником" := by
  have a := (oldFigures n x le).2.1
  constructor
  · rw [initialExcess,a]; rfl
  constructor
  · simp only [betweenTwo,initialExcess,a]; rfl
  unfold afterFullPayment; rw [a]
  by_cases h : x = n <;> simp [h] <;> rfl

theorem gapN (n x : Nat) (p : Path) (fit : fits (caseN n x).raw VChecks.p (cashLine n x) p = true)
    (g : Gap) (miss : entitlement (terms n) (nBook n x) (cashLine n x) p = .error g) :
    (nAnswer n x).review 3 p = .error g := by
  change Model.review (caseN n x).raw VChecks.p (nBook n x) 3 p = _
  simp [Model.review,Ledger.review,(nFigures n x).1,fit,
    show (cashLine n x).bearer = some 3 from rfl,show (nBook n x).terms = terms n from rfl,
    miss,pure,Except.pure,bind,Except.bind]

theorem notFull (n x own : Nat) (pos : 0 < x) (lt : x < n) :
    (nAnswer n x).review 3 .equalPair = .error .notSoleFull ∧
    (nAnswer n x).review 3 (.agreedShare own) = .error .notSoleFull ∧
    (nAnswer n x).review 3 (.incomingRight x true) = .error .notSoleFull := by
  have c := (nFigures n x).2.2.2.2.trans (Nat.min_eq_right (Nat.le_of_lt lt))
  have rem : (nBook n x).remaining ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt lt)
  refine ⟨gapN n x .equalPair rfl _ ?_,gapN n x (.agreedShare own) rfl _ ?_,
    gapN n x (.incomingRight x true) rfl _ ?_⟩
  all_goals
    simp [entitlement,attribution,c,rem,Path.pool,show (cashLine n x).bearer = some 3 from rfl,
      show (cashLine n x).event.fact = .paid 3 1 2 x from rfl,terms,VChecks.t,Nat.ne_of_gt pos,
      debtorRole,pure,Except.pure,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

theorem partialRecourse (n x own : Nat) (lt : x < n) (above : own < x) :
    (fileN n x).atTime cut cut = .ok (booked n x,joint) ∧
    betweenTwo (booked n x).account (division n own (by omega)) pair id 1 0 0 =
      some ⟨2,3,.perform (x-own)⟩ ∧
    Model.evaluate (caseN n x) = .ok (nAnswer n x) ∧
    (nAnswer n x).review 3 (.agreedShare own) = .error .notSoleFull ∧
    (nAnswer n x).review 3 (.incomingRight x true) = .error .notSoleFull ∧
    (nAnswer n x).review 3 (move x) = .ok ⟨3,move x,3,2,x,0⟩ := by
  have pos : 0 < x := by omega
  have le := Nat.le_of_lt lt
  have r := notFull n x own pos lt
  refine ⟨(oldRun n x pos le).1,?_,nSuccess n x pos,r.2.1,r.2.2,nPartial n x x pos le (by omega)⟩
  rw [(oldShare _ _ _ _ le _).2.1]
  simp [duty,Obligations.Money.paymentDuty,Nat.ne_of_gt (Nat.sub_pos_of_lt above)]

theorem agreed (n own : Nat) (pos : 0 < n) (valid : own ≤ n) :
    (fileN n n).atTime cut cut = .ok (booked n n,joint) ∧
    Model.evaluate (caseN n n) = .ok (nAnswer n n) ∧
    (nAnswer n n).review 3 (.agreedShare own) = .ok ⟨3,.agreedShare own,3,2,n-own,0⟩ ∧
    betweenTwo (booked n n).account (division n own valid) pair id 1 0 0 = duty 2 3 (n-own) ∧
    afterFullPayment (booked n n).account (division n own valid) pair id 1 0 .ordinary 0 =
      .ok (duty 2 3 (n-own)) := by
  have h := oldShare n n own 0 (Nat.le_refl n) valid
  refine ⟨(oldRun n n pos (Nat.le_refl n)).1,nSuccess n n pos,?_,h.2.1,by simpa using h.2.2⟩
  apply reviewN n n (.agreedShare own) rfl
  obtain ⟨_,bal,tot,_,c⟩ := nFigures n n
  simp [entitlement,attribution,c,bal,tot,Path.pool,show (cashLine n n).bearer = some 3 from rfl,
      show (cashLine n n).event.fact = .paid 3 1 2 n from rfl,terms,VChecks.t,Nat.ne_of_gt pos,
      Nat.not_lt.mpr valid,debtorRole,pure,Except.pure,bind,Except.bind]

theorem odd (n : Nat) (uneven : n % 2 = 1) :
    Division.equal? 2 n = none ∧ ¬(∃ m, m+m = n) ∧
    Model.evaluate (caseN n n) = .ok (nAnswer n n) ∧
    (nAnswer n n).review 3 .equalPair = .error .indivisible := by
  have pos : 0 < n := by omega
  refine ⟨?_,(odd_open n uneven).2,nSuccess n n pos,gapN n n .equalPair rfl _ ?_⟩
  · dsimp only [Division.equal?]
    split
    · rename_i h
      change n/2+(n/2+0) = n at h
      omega
    rfl
  obtain ⟨_,bal,tot,_,c⟩ := nFigures n n
  simp [entitlement,attribution,c,bal,tot,Path.pool,show (cashLine n n).bearer = some 3 from rfl,
      show (cashLine n n).event.fact = .paid 3 1 2 n from rfl,terms,VChecks.t,Nat.ne_of_gt pos,
      (odd_open n uneven).1,debtorRole,pure,Except.pure,bind,Except.bind]

theorem m2768B (m : Nat) (pos : 0 < m) :
    let n := 2*m
    (fileN n n).atTime cut cut = .ok (booked n n,joint) ∧
    (fileN n n).inside cut cut (fun _ x => x) = .ok (taken n 0) ∧
    betweenTwo (booked n n).account (Division.equal 2 m) pair id 1 0 0 = duty 2 3 m ∧
    Model.evaluate (caseN n n) = .ok (nAnswer n n) ∧
    (nAnswer n n).review 3 .equalPair = .ok ⟨3,.equalPair,3,2,m,0⟩ ∧
    (nAnswer n n).review 3 (.incomingRight n true) = .ok ⟨3,.incomingRight n true,3,2,n,0⟩ ∧
    (nAnswer n n).book.remaining = 0 ∧ n < m+n := by
  let n := 2*m
  have positive : 0 < n := by dsimp [n]; omega
  have le := Nat.le_refl n
  obtain ⟨_,bal,tot,_,c⟩ := nFigures n n
  have full : (nBook n n).remaining = 0 := bal.trans (Nat.sub_self _)
  have alone : (nBook n n).credited = (cashLine n n).credited := tot.trans c.symm
  have h := competing_bases (t := terms n) (b := nBook n n) (l := cashLine n n)
    (n := m) (x := n) rfl (by exact (show 3 ≠ 2 by decide)) rfl rfl full alone
    (c.trans (Nat.min_self _)) pos
  refine ⟨(oldRun n n positive le).1,(withTitle n n positive le).1,?_,nSuccess n n positive,
     reviewN n n .equalPair rfl _ _ h.1, reviewN n n (.incomingRight n true) rfl _ _ h.2.1,
     full,by omega⟩
  have attr := (oldFigures n n le).2.1
  change betweenTwo (booked n n).account (Division.equal 2 m) pair id 1 0 0 = _
  simp only [betweenTwo,initialExcess,attr]
  change duty 2 3 (n-m-0) = _
  rw [show n-m-0 = m by dsimp [n]; omega]

end Compare.D
