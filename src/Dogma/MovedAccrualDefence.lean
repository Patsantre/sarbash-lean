import Dogma.MovedAccrualBundle

set_option autoImplicit false

namespace Dogma.Cession.MovedAccrual
open InterestShare

theorem positiveRate (s : Scale) (n z : Nat) (p : 0 < s.numerator)
    (d : 0 < s.denominator) (e : z * s.denominator = n * s.numerator) :
    0 < z ↔ 0 < n := by
  constructor
  · intro a
    have l := Nat.mul_pos a d
    rw [e] at l
    exact Nat.pos_of_ne_zero (fun g => by simp [g] at l)
  · intro a
    have l := Nat.mul_pos a p
    rw [← e] at l
    exact Nat.pos_of_ne_zero (fun g => by simp [g] at l)



theorem Slice.thresholds {x h t z} (a : Slice x h t z) :
    let n := z.account.thenBase.total
    (0 < z.useFee.units ↔ 0 < n ∧ ¬Barrier x h t) ∧
    (0 < z.sanction.units ↔ Breach x h t n ∧ x.attributable = true) ∧
    (0 < z.cover.units ↔ Breach x h t n) ∧
    z.cover.units ≤ n ∧ z.cover.units ≤ x.cap := by
  obtain ⟨u,s,c,_⟩ := a.figures
  obtain ⟨cap,num,_⟩ := a.qualified.positive
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rcases u with ⟨b,v⟩|⟨b,d,e⟩
    · simp [b,v]
    · simp [b,positiveRate _ _ _ num d e]
  · rcases s with ⟨b,y,r⟩|⟨b,v⟩
    · simp only [b,y,and_self,iff_true]
      have g := a.qualified.tariff
      cases e : x.remedy with
      | fine n => simp [Tariff,e] at r g; omega
      | interest p =>
        simp only [Tariff,e] at r g
        exact (positiveRate _ _ _ g.1 r.1 r.2).mpr b.1
    · simp [b,v]
  · rcases c with ⟨b,v,w,k⟩|⟨b,v⟩
    · have := b.1
      exact ⟨iff_of_true (by omega) b,v,w⟩
    · simp [b,v]




def Collect (r : Line) (creditor payer : Person) (amount : Nat) :=
  0 < amount ∧ r.units = amount ∧ r.holder = creditor ∧ r.payer = payer

def Owner (m : Move) (c : Bundle.Term) (who : Person) :=
  (Bundle.Default .together c ∧ who = m.next) ∨
  (¬Bundle.Default .together c ∧ who = m.old)

theorem Entitled.person {m c k p r} (e : Entitled m c k p r) (who) :
    r.holder = who ↔ Owner m c who := by
  rcases e.2.2.2 with ⟨g,f⟩|⟨g,f⟩ <;> simp [Owner,g,f,eq_comm]

theorem Slice.collect_iff {x h t z} (a : Slice x h t z) (who payer : Person) (v : Nat) :
    let n := z.account.thenBase.total
    let m := x.file.move
    (Collect z.useFee who payer v ↔
      0 < v ∧ Price x h t n v ∧ Owner m x.price who ∧ m.debtor = payer) ∧
    (Collect z.sanction who payer v ↔
      0 < v ∧ Liability x h t n v ∧ Owner m x.liability who ∧ m.debtor = payer) ∧
    (Collect z.cover who payer v ↔
      0 < v ∧ Callable x h t n v ∧ Owner m x.security who ∧ x.guarantor = payer) := by
  obtain ⟨u,s,c,i,j,k⟩ := a.figures
  dsimp only
  simp only [Collect,i.person,j.person,k.person,i.2.2.1,j.2.2.1,k.2.2.1,
    ← price_iff,← charge_iff,← call_iff _ _ _ _ z.useFee.units z.sanction.units,
    (price_iff ..).mpr u,(charge_iff ..).mpr s,
    (call_iff _ _ _ _ z.useFee.units z.sanction.units _).mpr c,Option.some.injEq,and_self]



def satisfy (z : Panel) (fromBorrower fromSurety : Nat) :=
  let b := min fromBorrower z.account.thenBase.total
  let s := min (min fromSurety z.cover.units) (z.account.thenBase.total - b)
  (b,s,z.account.thenBase.total - b - s)

theorem Slice.once {x h t z} (a : Slice x h t z) (d g) :
    let p := satisfy z d g
    p.1 + p.2.1 + p.2.2 + z.account.thenBase.paid = x.file.original.b.units ∧
    p.2.1 ≤ z.cover.units ∧ p.2.1 ≤ x.cap := by
  have bal := a.balances.1
  have cap := a.thresholds.2.2.2.2
  simp only [satisfy]
  omega


def parallel (x : Loan) (h : Hearing) (t : Moment) (z : Panel) (k : Defence.Kind) :=
  make x.file z.account.share (clauses x) (question h t k) z.account.thenBase z.account.now

theorem Slice.parallel_iff {x h t z} (a : Slice x h t z) (k : Defence.Kind) (b : Answer) :
    InterestShare.evaluate x.file (clauses x) (question h t k) = some b ↔
      parallel x h t z k = b := by
  obtain ⟨valid,o,p,n,w,_⟩ := a.history
  have e : InterestShare.evaluate x.file (clauses x) (question h t k) =
      some (parallel x h t z k) :=
    (InterestShare.evaluate_iff ..).mpr ⟨valid,o,p,n,w,(make_iff ..).mp rfl⟩
  rw [e,Option.some.injEq]

theorem Slice.clocks {x h t z} (_a : Slice x h t z) :
    let q := question h t .interest
    Barrier x h t ↔ OnSide x.file q .sold ∧
      Defence.debtorLate .literal (delay x.file q) t = true ∧
      Defence.debtorLate .harmonised (delay x.file q) t = false := by
  dsimp only
  rw [← prevented_iff,prevented,twoClocks]
  simp [question,Query.ground,Moment.through,Defence.distinction]

theorem Slice.plea {x h t z} (a : Slice x h t z) (k : Defence.Kind) (i : Interest k) :
    opposed x.file z.account.share (clauses x) (question h t k) .sold = true ↔
      Barrier x h t ∧ h.proved = true := by
  have ev := (a.parallel_iff k _).mpr rfl
  have before : t.through h.submitted = true := a.history.1.2.1
  change opposed x.file (parallel x h t z k).share _ _ _ = true ↔ _
  rw [roles _ _ _ _ ev]
  simp only [Barrier,Prevented,OnSide,OriginalCase,BuyerCase,Grounds,question,Query.ground,
    Option.getD,delay,before,i,true_and,and_true,Moment.through]
  simp only [Moment.through] at before
  simp [before,and_or_left,or_and_right,and_assoc,and_comm,and_left_comm]



def basis (m : Move) (l : Line) (n : Nat) :=
  if l.holder = m.next then Pair.mk 0 n else Pair.mk n 0

theorem Slice.defence {x h t z} (a : Slice x h t z) (k : Defence.Kind) (i : Interest k)
    (l : Line) (same : follows (clauses x) k = true ↔ l.holder = x.file.move.next) :
    let b := parallel x h t z k
    let n := z.account.thenBase.total
    b.disputed = basis x.file.move l n ∧
    b.exempted = basis x.file.move l (if prevented x h t then n else 0) ∧
    b.objection = basis x.file.move l (if prevented x h t && h.proved then n else 0) := by
  have le := (paymentsBound _ _ _ _ a.history.2.2.1).1
  have w : weights z.account.share (clauses x) z.account.thenBase =
      ⟨0,z.account.thenBase.total⟩ := by
    have zero := Nat.eq_zero_of_le_zero (a.whole ▸ le)
    simp [weights,clauses,a.whole,zero,Base.total]
  have money : (delay x.file (question h t k)).money = true := by
    have m := a.qualified.bearing
    unfold Dogma.Interest.Positive at m
    rw [a.qualified.same] at m
    exact (Foreign.cashBond_iff ..).mpr ⟨m.1,m.2.1⟩
  have ex : exempt x.file (question h t k) .sold = prevented x h t := by
    rw [Bool.eq_iff_iff,exempt_iff,prevented_iff]
    exact ⟨fun g => g.1,fun g => ⟨g,money,i⟩⟩
  have op : opposed x.file z.account.share (clauses x) (question h t k) .sold =
      (prevented x h t && h.proved) := by
    rw [Bool.eq_iff_iff,a.plea k i,Bool.and_eq_true,prevented_iff]
  have yes : isInterest k = true := by simpa [isInterest] using i
  have go : follows (clauses x) (question h t k).kind =
      decide (l.holder = x.file.move.next) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact same
  have ii : isInterest (question h t k).kind = true := yes
  simp only [parallel,make,w,assess,select,go,ii,op,ex,ite_true,ite_self]
  by_cases eq : l.holder = x.file.move.next <;> simp [distribute,basis,eq]

theorem Slice.feeDefence {x h t z} (a : Slice x h t z) :
    let n := z.account.thenBase.total
    z.account.disputed = basis x.file.move z.useFee n ∧
    z.account.exempted = basis x.file.move z.useFee (if prevented x h t then n else 0) ∧
    z.account.objection = basis x.file.move z.useFee
      (if prevented x h t && h.proved then n else 0) := by
  have e := a.defence .interest (.inl rfl) z.useFee
    ((Bundle.take_iff ..).trans a.owners.1.symm)
  rw [(a.parallel_iff ..).mp ((InterestShare.evaluate_iff ..).mpr a.history)] at e
  exact e

theorem Slice.lateDefence {x h t z} (a : Slice x h t z) (s : Scale)
    (kind : x.remedy = .interest s) :
    let b := parallel x h t z .damagesInterest
    let n := z.account.thenBase.total
    b.disputed = basis x.file.move z.sanction n ∧
    b.exempted = basis x.file.move z.sanction (if prevented x h t then n else 0) ∧
    b.objection = basis x.file.move z.sanction
      (if prevented x h t && h.proved then n else 0) := by
  apply a.defence .damagesInterest (.inr rfl)
  simp [follows,clause,clauses,kind,link,Bundle.take_iff,a.owners.2.1]


theorem Slice.protected {x h t z} (a : Slice x h t z) :
    (0 < z.account.objection.total ↔
      0 < z.account.thenBase.total ∧ Barrier x h t ∧ h.proved = true) ∧
    (Barrier x h t →
      z.useFee.units = 0 ∧ z.sanction.units = 0 ∧ z.cover.units = 0) := by
  constructor
  · rw [a.feeDefence.2.2,← prevented_iff]
    cases prevented x h t <;> cases h.proved <;>
      by_cases j : z.useFee.holder = x.file.move.next <;>
        simp [basis,j,Pair.total]
  · intro b
    obtain ⟨u,s,c,_⟩ := a.thresholds
    have no : ¬Breach x h t z.account.thenBase.total := fun g => g.2.2 b
    simp [no,b] at u s c
    omega



def atFiling (x : Loan) (h : Hearing) := evaluate x h h.submitted

theorem filing_iff (x h r) :
    atFiling x h = some r ↔
    Allowed x h h.submitted r ∧ r.period.account.thenBase = r.period.account.now := by
  rw [atFiling,evaluate_iff]
  refine ⟨fun a => ⟨a,?_⟩,And.left⟩
  obtain ⟨_,_,b,n,_⟩ := a.2.1.history
  exact Option.some.inj (((point_iff ..).mpr b).symm.trans ((point_iff ..).mpr n))




theorem paidOff {x h t r} (a : Allowed x h t r) (paid : r.period.account.now.total = 0) :
    ∃ v, atFiling x h = some v ∧ v.transfer = r.transfer ∧ v.companions = r.companions ∧
      v.period.account.thenBase.total = 0 ∧ v.period.useFee.units = 0 ∧
      v.period.sanction.units = 0 ∧ v.period.cover.units = 0 := by
  obtain ⟨u,p,w⟩ := a
  obtain ⟨⟨d,_,f,g⟩,o,_,n,_⟩ := p.history
  let q := question h h.submitted .interest
  let b := make x.file r.period.account.share (clauses x) q
    r.period.account.now r.period.account.now
  have account : PermittedAnswer x.file (clauses x) q b :=
    ⟨⟨d,by simp [q,question,Moment.through],f,g⟩,o,n,n,Or.inr (Or.inl p.whole),
      (make_iff ..).mp rfl⟩
  have time : x.issued.through h.submitted = true := by
    have e := p.qualified.issued
    change x.file.move.date.through h.submitted = true at d
    simp only [Moment.through_iff] at e d ⊢
    omega
  have zero : b.thenBase.total = 0 := paid
  have fee : priceAt x h h.submitted b.thenBase.total = some 0 := by
    rw [zero]
    simp [priceAt,Scale.exact,p.qualified.positive.2.2]
  have no : failed x h h.submitted b.thenBase.total = false := by simp [failed,zero]
  have fine : chargeAt x h h.submitted b.thenBase.total = some 0 := by simp [chargeAt,no]
  let m := x.file.move
  let z : Panel := ⟨b,issue m x.price .creditInterest m.debtor 0,
    issue m x.liability x.remedy.kind m.debtor 0,issue m x.security .guaranty x.guarantor 0⟩
  have computed : bill x h h.submitted b = some z := by
    simp only [bill,fee,fine,Option.bind_eq_bind,Option.some_bind,callAt,no,if_false,
      Bool.false_eq_true]
    rfl
  have cut : Slice x h h.submitted z :=
    ⟨p.qualified,time,account,p.whole,((bill_iff ..).mp computed).2⟩
  exact ⟨⟨r.transfer,z,r.acquired,r.companions⟩,
    (evaluate_iff ..).mpr ⟨u,cut,w⟩,rfl,rfl,zero,rfl,rfl,rfl⟩

end Dogma.Cession.MovedAccrual
