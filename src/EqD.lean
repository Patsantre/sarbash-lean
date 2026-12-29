import EqDSums
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.PluralObligation
open Obligations.PluralObligation.Recourse (betweenTwo)
set_option maxHeartbeats 650000

def oldAlternatives (m : Nat) (p : Path) (v : Duty) : Prop :=
  let f := fileN (2*m) (2*m)
  (p = .equalPair ∧ ∃ s d, f.atTime cut cut = .ok (s,d) ∧
    v = betweenTwo s.account (Division.equal 2 m) pair id 1 0 0) ∨
  (p = .incomingRight (2*m) true ∧ ∃ t, f.inside cut cut (fun _ x => x) = .ok t ∧
    v = t.subrogation)

def zAlternatives (m : Nat) (p : Path) (v : Duty) : Prop :=
  (p = .equalPair ∨ p = .incomingRight (2*m) true) ∧
  ∃ a c, Model.evaluate (caseN (2*m) (2*m)) = .ok a ∧ a.review 3 p = .ok c ∧
    v = duty c.debtor c.holder c.due



theorem alternatives (m : Nat) (pos : 0 < m) (p : Path) (v : Duty) :
    oldAlternatives m p v ↔ zAlternatives m p v := by
  obtain ⟨cash,title,reg,eval,half,allPaid,_,_⟩ := m2768B m pos
  constructor
  · rintro (⟨rfl,s,d,run,h⟩ | ⟨rfl,t,run,h⟩)
    · rw [cash] at run
      cases Except.ok.inj run
      exact ⟨Or.inl rfl,_,_,eval,half,h.trans reg⟩
    rw [title] at run
    cases Except.ok.inj run
    exact ⟨Or.inr rfl,_,_,eval,allPaid,h⟩
  rintro ⟨branch,a,c,run,claim,h⟩
  rw [eval] at run
  cases Except.ok.inj run
  rcases branch with rfl | rfl
  · rw [half] at claim
    cases Except.ok.inj claim
    exact Or.inl ⟨rfl,_,_,cash,h.trans reg.symm⟩
  rw [allPaid] at claim
  cases Except.ok.inj claim
  exact Or.inr ⟨rfl,_,title,h⟩

theorem afterPayment (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (paid : 0 < r) (within : r ≤ x)
    (q : Path) (same : q.pool = .credited) {c : Claim}
    (reviewed : (paidAnswer n x r).review 3 q = .ok c) :
    Model.evaluate (withN n x r) = .ok (paidAnswer n x r) ∧ q = move x ∧
    c = ⟨3,move x,3,2,x,r⟩ := by
  have entry : Line.mk (repay r) (nBook n x).remaining
      (.reimbursement 3 (move x) 2 (whyPay x)) ∈ (paidAnswer n x r).book.entries := by
    simp [paidAnswer,paidBook,Book.post,nBook]
  have eq : move x = q := (noStack reviewed entry rfl same.symm).1
  rw [← eq, paidReview n x r pos le within] at reviewed
  exact ⟨(paidResult n x r pos le paid).trans (if_pos within),eq.symm,(Except.ok.inj reviewed).symm⟩

theorem extensionN (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (within : r ≤ x)
    (es : List Event) (later : ∀ e ∈ es, (inputN n x r).raw.asOf < e.day)
    (well : Timeline.Valid (inputN n x r).raw.terms ((inputN n x r).raw.events ++ es)) :
    let h := inputN n x r
    oldView (oldN n x r) (move x) =
      fromZ 3 (move x) (Model.evaluate {h with raw := {h.raw with events := h.raw.events ++ es}}) := by
  have ok : ∃ a, Model.evaluate (inputN n x r) = .ok a := by
    by_cases h : r = 0
    · rw [inputN,if_pos h]; exact ⟨_,nSuccess n x pos⟩
    rw [inputN,if_neg h,paidResult n x r pos le (by omega),if_pos within]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := ok
  have ext := noFuture ha es later well
  dsimp only
  rw [ext,← ha]
  exact (statutory n x r pos le within).1

theorem suretyEncoding (n x r : Nat) :
    let h := caseP n x
    let f := recoveredP n x [⟨3,r⟩]
    h.raw.events = [opening,policy n,tender x] ∧
    (policy n).fact = .security h.raw.terms.original n false ∧
    (tender x).fact = .paid h.raw.terms.surety h.raw.terms.creditor h.raw.terms.original x ∧
    prior h.raw (tender x) = prevP n ∧
    h.through = some 3 ∧ h.rules.breachD = some 2 ∧ h.rules.funds = .ownExpense ∧
    f.loan.id = h.raw.terms.debt ∧ f.loan.principal = h.raw.terms.principal ∧
    f.loan.debtor = h.raw.terms.original ∧ f.loan.creditor = h.raw.terms.creditor ∧
    f.terms.id = (policy n).id ∧ f.terms.surety = h.raw.terms.surety ∧
    f.terms.totalPaymentLimit = some n ∧
    f.journal.map (fun e => (e.debt,e.day,e.under,e.amount)) =
      [(h.raw.terms.debt,(tender x).day,some (policy n).id,x)] ∧
    (withP n x r).rules.reimbursements = [⟨4,3,.suretyRight⟩] ∧
    prior (withP n x r).raw (pBack r) = h.raw ∧
    f.returnedToSurety.map (fun e => (e.day,e.amount)) = [((pBack r).day,r)] := by
  repeat' first | apply And.intro | rfl

def merged (r : Nat) :=
  let f := moreN nextN
  {f with
    journal := f.journal ++ ([⟨7,5,⟨3,5⟩,.internalPayment .subrogation 2 3 1 r⟩] : List Row),
    facts := { f.facts with completeThrough := ⟨3,5⟩ },
    debt := { f.debt with through := ⟨3,5⟩ }}
def linkedToFirst (r : Nat) := VChecks.inp
  [opening,pact,outlay 1,nextN,VChecks.e 5 3 (.paid 2 3 2 r)] 3
  {VChecks.p with reimbursements := [⟨5,3,move 1⟩]} (terms 2)

theorem pooledLimit :
    statutoryTotals (merged 2) ⟨3,5⟩ = .ok (2,2,0,none,none) ∧
    Model.evaluate (linkedToFirst 2) = .error (.money (.recoveryOverrun 5 3 2 1)) ∧
    statutoryTotals (merged 1) ⟨3,5⟩ = .ok (2,1,0,duty 2 3 1,none) ∧
    enquire (linkedToFirst 1) 3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,1⟩) ∧
    enquire (linkedToFirst 1) 4 (move 1) = .ok (0,0,.ok ⟨4,move 1,3,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

def earlyReturn := {repay 1 with order := 2}
theorem prefixChecks :
    (fileN 1 1 [earlyReturn]).internalAt cut cut = .error .internalAccount ∧
    asUnknown (VChecks.inp [opening,pact,earlyReturn,outlay 1] 3 (withPay 1) (terms 1)) = some 4 ∧
    statutoryTotals (fileN 1 1 [repay 1]) = .ok (1,1,0,none,none) ∧
    enquire (withN 1 1 1) 3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,1⟩) ∧
    (fileN 1 1 [repay 0]).internalAt cut cut = .ok (acc 1 0) ∧
    Model.evaluate (withN 1 1 0) = .error (.money (.zeroAmount 4)) ∧
    Model.evaluate (caseN 1 0) = .error (.money (.zeroAmount 3)) ∧
    (fileN 1 0).internalAt cut cut = .ok (acc 0 0) ∧
    (fileN 1 1).internalAt ⟨3,3⟩ cut = .ok (acc 1 0) ∧
    enquire (VChecks.inp [opening,pact,outlay 1, VChecks.e 4 4 (.paid 2 1 2 1)] 3 VChecks.p (terms 1))
      3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

def bothSources : Selection := fun x =>
  if x = 3 then some ⟨3,move 1,3,2,1,1⟩ else if x = 4 then some ⟨4,move 1,3,2,1,0⟩ else none

theorem twoSelected :
    ∃ a, Model.evaluate (linkedToFirst 1) = .ok a ∧ CreditedAt a bothSources ∧
      total (counted bothSources) a.book.entries = 2 ∧ a.book.remaining = 0 ∧
      2 = a.book.cash := by
  have computed : (Model.evaluate (linkedToFirst 1)).map (fun a =>
      (total (counted bothSources) a.book.entries,a.book.remaining,a.book.cash)) =
      .ok (2,0,2) := rfl
  obtain ⟨_,_,_,first,second⟩ := pooledLimit
  cases h : Model.evaluate (linkedToFirst 1) with
  | error e => rw [h] at computed; contradiction
  | ok a =>
    simp only [enquire,h,Except.map,Except.ok.injEq,Prod.mk.injEq] at computed first second
    refine ⟨a,rfl,?_,computed.1,computed.2.1,computed.2.2.symm⟩
    intro id c chosen
    unfold bothSources at chosen
    split at chosen
    · rename_i is3
      cases Option.some.inj chosen
      rw [is3]
      exact ⟨first.2.2,rfl⟩
    split at chosen
    · rename_i is4
      cases Option.some.inj chosen
      rw [is4]
      exact ⟨second.2.2,rfl⟩
    contradiction

theorem smallestAgreed :
    recN (fileN 2 1) = .ok (some none) ∧
    betweenTwo (booked 2 1).account (division 2 0 (by decide)) pair id 1 0 0 = duty 2 3 1 ∧
    enquire (caseN 2 1) 3 (.agreedShare 0) = .ok (1,0,.error .notSoleFull) ∧
    enquire (caseN 2 2) 3 (.agreedShare 0) = .ok (0,0,.ok ⟨3,.agreedShare 0,3,2,2,0⟩) ∧
    (∀ n x own : Nat, own < x → x < n → 1 ≤ x ∧ 2 ≤ n) := by
  repeat' first | apply And.intro | rfl
  intro n x own h k
  omega

theorem smallestExcess :
    (pairOld 1 1 1 2).post.map (·.toPaymentSplit) = .ok ⟨0,2,1⟩ ∧
    (remedy .refundFromCreditor (pairOld 1 1 1 2)).map (·.claim .creditorToSurety) =
      .ok (duty 1 4 1) ∧
    enquire (pairZ 1 1 1 2) 4 .refund = .ok (0,2,.ok ⟨4,.refund,4,1,2,0⟩) ∧
    (∀ r e cash : Nat, 0 < r → r < e → e ≤ cash → 2 ≤ cash) := by
  repeat' first | apply And.intro | rfl
  intro r e cash h k g
  omega

def laterDue : Dossier :=
  let f := fileN 1 1
  {f with debt := {f.debt with exercise := {maturity := .fixed ⟨4,4,by decide⟩}}}

theorem dueBoundary :
    (laterDue.inside cut cut (fun _ n => n)).map (fun t => (t.title,t.subrogation)) =
       .ok ((taken 1 0).title,duty 2 3 1) ∧
    (laterDue.inside cut cut (fun _ n => n) true).map (fun t => (t.title,t.subrogation)) =
       .ok ((taken 1 0).title,none) ∧
    ((fileN 1 1).inside cut cut (fun _ n => n) true).map (·.subrogation) =
       .ok (duty 2 3 1) ∧
    ((excepted (.compensate 1 1 2)).inside cut cut (fun _ n => n) true).map (·.compensation) =
       .error .evidence ∧
    enquire (caseN 1 1) 3 (move 1) = .ok (0,0,.ok ⟨3,move 1,3,2,1,0⟩) := by
  repeat' first | apply And.intro | rfl

def released := VChecks.e 2 2 (.agreed .creditorAndIncoming false true)
def aloneN (e : Event) := VChecks.inp [opening,released,e] 3 VChecks.p (terms 1)

theorem releasedBoundary :
    statutoryTotals (makeFile (terms 1) (stamp opening) cut 2 (external .principal paysSelf).toList (some (stamp released)) .release)
      = .ok (0,0,1,none,none) ∧
    enquire (aloneN paysSelf) 3 (move 1) = .ok (0,0,.error .outsideScope) ∧
    enquire (aloneN paysSelf) 3 .equalPair = .ok (0,0,.error .outsideScope) ∧
    asUnknown (aloneN (outlay 1)) = some 3 := by
  repeat' first | apply And.intro | rfl

end Compare.D
