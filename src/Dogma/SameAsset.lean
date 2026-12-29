import Dogma.ReserveInKind



set_option autoImplicit false

namespace Dogma.Reserve.SameAsset
open Refunds (Case History Resolution)


structure Need where
  creditor : Person
  asset : Thing
  deriving DecidableEq

structure Result where
  account : Resolution
  shortfall : Nat
  obtained : Nat
  deriving DecidableEq, Repr



def assess (x : Case) (xs : History) (t : Moment) (n : Need) : Option Result := do
  let z ← InKind.returnFile x xs t
  let k := z.detail.used
  let left := (Position.owed x.file.due k).remaining
  let got := if z.fromHolder == n.creditor && x.file.funding.asset == n.asset then k else 0
  return ⟨z, left, got⟩

def cutoff (x : Case) (t : Moment) := beforeEnd t (Refunds.seen x t)



def Occasion (r : Reading) (f : File) (t : Moment) : Prop :=
  f.trigger.deal = f.pact.deal ∧ f.trigger.event = f.pact.event ∧
  f.funding.time.through f.trigger.atTime = true ∧
  f.trigger.atTime.through f.pact.untilDay = true ∧ f.trigger.atTime.through t = true ∧
  f.born.through f.trigger.atTime = true ∧
  (r = .automatic ∨ ∃ a, f.instruction = some a ∧ a.deal = f.pact.deal ∧
    a.debt = f.pact.debt ∧ a.author = f.pact.holder ∧
    f.trigger.atTime.through a.atTime = true ∧ a.atTime.through t = true)

theorem use_iff {f t} (h : InKind.Itemized f t) (r v) :
    covered r v f t = true ↔ Occasion r f t := by
  obtain ⟨g,b,i,p,q,a,w⟩ := h
  rw [covered_iff]
  simp [Used,Occasion,g,b,i,p,q,a,show eligible f.pact.asset .delivery = true by
    rw [← a]; exact (identified _).mpr w]

theorem same_object {f t} (h : InKind.Itemized f t) :
    f.funding.asset = f.due.asset ∧ f.funding.payee = f.due.creditor ∧ 0 < f.funding.sent := by
  obtain ⟨g,_,_,_,q,a,_⟩ := h
  obtain ⟨_,_,_,_,_,toHolder,item,_,_,pos⟩ := (given_iff ..).mp g
  exact ⟨item.trans a.symm,toHolder.trans q.symm,pos⟩

theorem bonds_iff {f t} (g : given f.pact f.funding t = true)
    (b : f.due.basis = .delivery) (i : f.due.id = f.pact.debt)
    (p : f.due.debtor = f.pact.giver) (q : f.due.creditor = f.pact.holder)
    {u v : Key} (sent : f.funding.asset = .bonds u) (due : f.due.asset = .bonds v) :
    InKind.covers f t = true ↔ u = v := by
  rw [InKind.exact]
  constructor
  · intro h
    simpa [sent,due] using (same_object h).1
  · rintro rfl
    have a := ((given_iff ..).mp g).2.2.2.2.2.2.1
    exact ⟨g,b,i,p,q,due.trans (sent.symm.trans a),.bonds _ due⟩

theorem draw_iff {f t} (h : InKind.Itemized f t) (r v k) :
    draw r v f t = k ↔
      (Occasion r f t ∧ k = min f.funding.sent f.due.amount) ∨
      (¬ Occasion r f t ∧ k = 0) := by
  rw [← use_iff h r v]
  cases u : covered r v f t <;> simp [draw,u,eq_comm]



def Allocation (x : Case) (t : Moment) (a : Account) : Prop :=
  let f := x.file
  let m := cutoff x t
  InKind.Itemized f m ∧
  (∀ d, x.discharge = some d → d.through t = true → f.born.through d = true) ∧
  ((Occasion x.mode f m ∧ a.used = min f.funding.sent f.due.amount) ∨
   (¬ Occasion x.mode f m ∧ a.used = 0)) ∧
  allocate f.pact (atClose x.mode f m a.used) a.used (f.funding.sent - a.used)
    (close f t (Refunds.seen x t) a.used) x.redirect = some a

private theorem by_cutoff {x : Case} {t} (h : InKind.Itemized x.file (cutoff x t)) :
    InKind.Itemized x.file t := by
  obtain ⟨g,w⟩ := h
  obtain ⟨a,b,c,d,e,f,i,j,k,l⟩ := (given_iff ..).mp g
  have u : (cutoff x t).through t = true := (earlier ..).1
  refine ⟨(given_iff ..).mpr ⟨a,b,c,d,e,f,i,?_,k,l⟩,w⟩
  simp only [Moment.through_iff] at u j ⊢
  omega

theorem allocation_iff (x t a) :
    InKind.Itemized x.file t ∧ Refunds.amount x t = some a ↔ Allocation x t a := by
  have s := settlement_iff x.mode x.view x.file t (Refunds.seen x t) x.redirect a
  dsimp only at s
  rw [Refunds.active,s]
  constructor
  · rintro ⟨⟨_,facts⟩,dates,g,_,_,_,_,alloc⟩
    have h : InKind.Itemized x.file (cutoff x t) := ⟨g,facts⟩
    have k := (balance _ _ _ _ _ _ _ alloc).1
    refine ⟨h,dates,(draw_iff h ..).mp k.symm,?_⟩
    rw [k]; exact alloc
  · rintro ⟨h,dates,splitUse,alloc⟩
    have k := (draw_iff h x.mode x.view _).mpr splitUse
    refine ⟨by_cutoff h,dates,?_⟩
    obtain ⟨g,b,i,p,q,a,w⟩ := h
    rw [← k] at alloc
    exact ⟨g,i,p,q,.inl ((delivery _ _ b).mpr ⟨i,p,q,a,w⟩),alloc⟩



def Statement (x : Case) (xs : History) (t : Moment) (z : Resolution) : Prop :=
  Allocation x t z.detail ∧ Trace.Admissible (Refunds.atTime xs t) ∧
  Refunds.Timely x xs t ∧ z.fromHolder = x.file.pact.holder ∧ z.forGiver = x.file.pact.giver ∧
  z.paid = Refunds.received x xs t ∧ z.paid + z.remaining = z.detail.back

theorem reference_iff (x xs t z) :
    InKind.returnFile x xs t = some z ↔ Statement x xs t z := by
  rw [InKind.sameReturns,Refunds.settles,← and_assoc,allocation_iff]
  rfl

def Wants (f : File) (n : Need) : Prop :=
  f.due.creditor = n.creditor ∧ f.due.asset = n.asset

def Answer (x : Case) (xs : History) (t : Moment) (n : Need) (y : Result) : Prop :=
  Statement x xs t y.account ∧
  y.shortfall + y.account.detail.used = x.file.due.amount ∧
  ((Wants x.file n ∧ y.obtained = y.account.detail.used) ∨
   (¬ Wants x.file n ∧ y.obtained = 0))

theorem answer_iff (x xs t n y) : assess x xs t n = some y ↔ Answer x xs t n y := by
  cases y with
  | mk z left got =>
    unfold Answer
    simp only [← reference_iff]
    cases eq : InKind.returnFile x xs t with
    | none => simp [assess,eq]
    | some a =>
      have h := (InKind.sameReturns ..).mp eq
      have identity := same_object h.1
      have payee := (Refunds.conservation h.2).1.trans identity.2.1
      have settled := ((Refunds.active ..).mp ((Refunds.settles ..).mp h.2).1).2
      have bound := (no_repeat _ _ _ _ _ _ _ settled).2.2
      simp only [assess,eq,Option.bind_eq_bind,Option.some_bind,Option.pure_def,Option.some.injEq,
        Result.mk.injEq,(Position.archived ..).1,payee,identity.1,Bool.and_eq_true,
        beq_iff_eq,Wants]
      apply and_congr_right
      intro e
      subst z
      by_cases w : x.file.due.creditor = n.creditor ∧ x.file.due.asset = n.asset <;> simp [w] <;> omega

theorem rejected_iff (x xs t n) :
    assess x xs t n = none ↔ ¬ ∃ y, Answer x xs t n y := by
  simp only [← answer_iff]
  cases assess x xs t n <;> simp

variable {x : Case} {xs : History} {t : Moment} {n : Need} {y : Result}


theorem independent (x xs t n n') :
    (assess x xs t n).map (fun y => (y.account,y.shortfall)) =
    (assess x xs t n').map (fun y => (y.account,y.shortfall)) := by
  cases h : InKind.returnFile x xs t <;> simp [assess,h]

theorem conservation (h : assess x xs t n = some y) :
    y.shortfall + y.account.detail.used = x.file.due.amount ∧
    y.account.detail.used + y.account.detail.toOther + y.account.detail.held +
      y.account.paid + y.account.remaining = x.file.funding.sent ∧
    y.obtained ≤ y.account.detail.used := by
  obtain ⟨a,b,c⟩ := (answer_iff ..).mp h
  exact ⟨b,(InKind.security ((reference_iff ..).mpr a)).2.2,by rcases c with c|c <;> omega⟩

theorem obtained_iff (h : assess x xs t n = some y) (k : Nat) (pos : 0 < k) :
    y.obtained = k ↔ Wants x.file n ∧ Occasion x.mode x.file (cutoff x t) ∧
      min x.file.funding.sent x.file.due.amount = k := by
  obtain ⟨a,_,c⟩ := (answer_iff ..).mp h
  rcases a.1.2.2.1 with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases c with ⟨w,g⟩|⟨w,g⟩ <;> simp [u,v,w,g,Ne.symm (Nat.ne_of_gt pos)]

theorem receives_iff (h : assess x xs t n = some y) :
    0 < y.obtained ↔ Wants x.file n ∧ Occasion x.mode x.file (cutoff x t) ∧
      0 < x.file.due.amount := by
  have p := (same_object ((answer_iff ..).mp h).1.1.1).2.2
  constructor
  · intro pos
    obtain ⟨w,e,m⟩ := (obtained_iff h _ pos).mp rfl
    exact ⟨w,e,by omega⟩
  · rintro ⟨w,e,q⟩
    have j := (obtained_iff h (min x.file.funding.sent x.file.due.amount)
      (by omega)).mpr ⟨w,e,rfl⟩
    omega


def fulfilled (z : Result) := decide (0 < z.obtained) && z.shortfall == 0

theorem fulfilled_iff (h : assess x xs t n = some y) :
    fulfilled y = true ↔ Wants x.file n ∧ Occasion x.mode x.file (cutoff x t) ∧
      0 < x.file.due.amount ∧ x.file.due.amount ≤ x.file.funding.sent := by
  have eq := (conservation h).1
  have branch := ((answer_iff ..).mp h).1.1.2.2.1
  simp only [fulfilled,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,receives_iff h]
  rcases branch with ⟨e,a⟩|⟨e,_⟩
  · have k : y.shortfall = 0 ↔ x.file.due.amount ≤ x.file.funding.sent := by omega
    simp [e,k,and_assoc]
  · simp [e]

theorem zero_draw_iff (h : assess x xs t n = some y) :
    y.account.detail.used = 0 ↔ x.file.due.amount = 0 ∨
      ¬ Occasion x.mode x.file (cutoff x t) := by
  have a := ((answer_iff ..).mp h).1.1
  have p := (same_object a.1).2.2
  rcases a.2.2.1 with ⟨e,u⟩|⟨e,u⟩ <;> simp [e,u] <;> omega

theorem zero_debt_iff (h : assess x xs t n = some y) :
    x.file.due.amount = 0 ↔ y.account.detail.used = 0 ∧ y.shortfall = 0 := by
  have := (conservation h).1
  omega



theorem zero_five (h : assess x xs t n = some y) (five : x.file.funding.sent = 5)
    (zero : x.file.due.amount = 0)
    (live : ∀ d, x.discharge = some d → d.through t = false)
    (event : occurs x.file.pact x.file.funding x.file.trigger t = true) :
    y.account.detail = ⟨0,0,5,0,false⟩ ∧ y.account.paid = 0 ∧ y.account.remaining = 0 ∧
    y.shortfall = 0 ∧ y.obtained = 0 ∧ fulfilled y = false := by
  obtain ⟨u,r⟩ := (zero_debt_iff h).mp zero
  have l := (conservation h).2.2
  have z : y.obtained = 0 := by omega
  have a := ((answer_iff ..).mp h).1
  have alloc := a.1.2.2.2
  have s : close x.file t (Refunds.seen x t) 0 = false := by
    cases e : x.discharge with
    | none => simp [close,Refunds.seen,e,Option.filter,Option.any,event]
    | some d => simp [close,Refunds.seen,e,Option.filter,Option.any,event,live d e]
  simp only [u,s,five,Nat.sub_zero,allocate,Bool.false_eq_true,if_false,Option.some.injEq] at alloc
  have total := a.2.2.2.2.2.2
  rw [← alloc] at total ⊢
  simp [z,r,fulfilled] at total ⊢
  omega



theorem exists_iff (x : Case) (t n) (live : x.discharge = none) (one : x.redirect = .none) :
    (∃ y, assess x [] t n = some y) ↔ InKind.Itemized x.file t := by
  constructor
  · rintro ⟨z,h⟩
    exact by_cutoff ((answer_iff ..).mp h).1.1.1
  · intro h
    have rel : related x.file = true := by
      obtain ⟨_,_,i,p,q,_⟩ := h
      simp [related,i,p,q]
    have m : ∃ a, Refunds.amount x t = some a := by
      simp only [Refunds.amount,Refunds.seen,live,Option.filter,dated,Option.all,
        settle,beforeEnd,one,h.1,applicable,rel]
      cases close x.file t none (draw x.mode x.view x.file t) <;> simp [allocate,other]
    obtain ⟨a,p⟩ := m
    simp [assess,InKind.returnFile,(InKind.exact ..).mpr h,Refunds.decideOn,p,
      Refunds.received,Refunds.atTime,Refunds.total,Trace.ordered]

theorem satisfaction_iff (x : Case) (t n) (live : x.discharge = none) (one : x.redirect = .none) :
    (∃ y, assess x [] t n = some y ∧ fulfilled y = true) ↔
      InKind.Itemized x.file t ∧ Wants x.file n ∧ Occasion x.mode x.file t ∧
      0 < x.file.due.amount ∧ x.file.due.amount ≤ x.file.funding.sent := by
  have endTime : cutoff x t = t := by simp [cutoff,Refunds.seen,live,Option.filter,beforeEnd]
  constructor
  · rintro ⟨z,h,p⟩
    exact ⟨(exists_iff x t n live one).mp ⟨z,h⟩,
      by simpa only [endTime] using (fulfilled_iff h).mp p⟩
  · rintro ⟨a,b⟩
    obtain ⟨z,h⟩ := (exists_iff x t n live one).mpr a
    exact ⟨z,h,(fulfilled_iff h).mpr (by rwa [endTime])⟩



def verified (x : Case) (e : Item Steps.Credit) (xs t n) :=
  let w := x.file.funding
  if e.what.received && e.deal == w.deal && e.time == w.time && e.what.sender == w.payer &&
      e.what.recipient == w.payee && e.what.asset == w.asset && e.what.units == w.sent then
    assess x xs t n
  else none

theorem verified_iff (x : Case) (e : Item Steps.Credit) (xs t n y) :
    verified x e xs t n = some y ↔
      e.what.received = true ∧ e.deal = x.file.funding.deal ∧ e.time = x.file.funding.time ∧
      e.what.sender = x.file.funding.payer ∧ e.what.recipient = x.file.funding.payee ∧
      e.what.asset = x.file.funding.asset ∧ e.what.units = x.file.funding.sent ∧
      Answer x xs t n y := by
  have guard (b : Bool) (v : Option Result) :
      (if b then v else none) = some y ↔ b = true ∧ v = some y := by cases b <;> simp
  simp only [verified,guard]
  simp only [answer_iff,Bool.and_eq_true,beq_iff_eq,and_assoc]



theorem acquisition {e : Item Steps.Credit} (h : verified x e xs t n = some y)
    (pos : 0 < y.obtained) :
    e.what.received = true ∧ e.what.recipient = n.creditor ∧ e.what.asset = n.asset ∧
    Transferable n.asset ∧ y.obtained = min e.what.units x.file.due.amount ∧
    y.obtained + y.shortfall = x.file.due.amount := by
  obtain ⟨paid,_,_,_,p,a,count,z⟩ := (verified_iff ..).mp h
  have item := z.1.1.1
  obtain ⟨obj,who,_⟩ := same_object item
  obtain ⟨⟨creditor,wanted⟩,_,amount⟩ := (obtained_iff ((answer_iff ..).mpr z) _ pos).mp rfl
  have exactUse : y.obtained = y.account.detail.used := by
    rcases z.2.2 with ⟨_,yes⟩|⟨_,no⟩
    · exact yes
    · omega
  refine ⟨paid,p.trans (who.trans creditor),a.trans (obj.trans wanted),?_,?_,?_⟩
  · rw [← wanted]; exact item.2.2.2.2.2.2
  · rw [count,amount]
  · rw [exactUse,Nat.add_comm,z.2.1]



theorem closed_iff (h : assess x xs t n = some y) :
    y.account.detail.closed = true ↔
      (∃ d, x.discharge = some d ∧ d.through t = true) ∨
      (x.file.pact.untilDay.earlier t = true ∧
        occurs x.file.pact x.file.funding x.file.trigger t = false) ∨
      (0 < y.account.detail.used ∧ y.shortfall = 0) := by
  have a := (answer_iff ..).mp h
  have p := (InKind.sameReturns ..).mp ((reference_iff ..).mpr a.1)
  have b := p.1.2.1
  have eq := a.2.1
  have z : (Position.owed x.file.due y.account.detail.used).outstanding = y.shortfall := by
    rw [(Position.archived ..).2, laterPart,b]
    simp; omega
  rw [Refunds.timing p.2,z]

end Dogma.Reserve.SameAsset
