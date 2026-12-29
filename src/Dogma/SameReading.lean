import Dogma.ReadingLimits




set_option autoImplicit false
namespace Dogma.Repeat.Common
open Life Life.Ledger Mixed Revision Integrated

inductive ElectionRule where

  | recorded

  | paymentsOnly

  | whenSilent


  | fullDocument
  deriving Repr, DecidableEq

structure Plan where
  notice : Repeat.Reading
  election : ElectionRule
  trigger : FilingReview.Reading
  deriving Repr, DecidableEq



structure History where
  e : Episode
  file : FilingReview.Report
  recorded : Option Path
  actual : Integrated.Routes
  returned : Nat
  deriving Repr, DecidableEq

def collect (z : Integrated.Report) (s : Supplement) (e : Episode) : History :=
  ⟨e,(z.query s.source).regress,z.answer.choice s.source,z.routes s.source .excess,
    (z.query s.source).balance.returned⟩

def History.cash (h : History) : Receipts :=
  ⟨FilingReview.totalPaid (h.file.receipts.filter (fun a => a.mark.path == .refund)),
    h.file.received⟩

def History.filedFully (h : History) :=
  h.e.act== .yes && h.file.fullFiling .checkBalance h.e.claim.limit

def History.pick (h : History) (r : ElectionRule) : Option Path :=
  if r=.paymentsOnly then
    if h.actual.payments.isEmpty then none else h.recorded
  else match h.recorded with
  | some x => some x
  | none =>
    if r ≠ .recorded ∧ h.filedFully
    then some .repeatRegress else none

theorem noSwitch (h : History) (r : ElectionRule) (x : Path) (a : h.recorded=some x)
    (v : r≠.paymentsOnly ∨ h.actual.payments≠[]) :
    h.pick r=some x := by
  rcases v with k|k
  · simp [History.pick,a,k]
  cases e : h.actual.payments with
  | nil => contradiction
  | cons => simp [History.pick,a,e,List.isEmpty]

theorem bindingPayment (h : History) (r : ElectionRule) (x : Path)
    (a : h.recorded=some x) {m} (mem : m ∈ h.actual.payments) :
    h.pick r=some x := noSwitch h r x a (Or.inr (by intro e;rw [e] at mem;contradiction))

def History.permitted (h : History) (r : ElectionRule) (p : Rights) :=
  let c := h.cash
  let n := h.e.claim.limit
  (c.fromCreditor+c.fromDebtor == h.actual.paid) &&
  match h.pick r with
  | none => h.actual.paid == 0
  | some .refund => p.refund && !(r== .fullDocument && h.filedFully) && admissible n p (some .creditor) c
  | some .repeatRegress => p.regress && admissible n p (some .debtor) c
  | _ => false

theorem validPayment (h : History) (r : ElectionRule) (p : Rights)
    (picked : h.pick r = some .repeatRegress) :
    h.permitted r p = true ↔ h.cash.fromCreditor+h.cash.fromDebtor=h.actual.paid ∧
      p.regress=true ∧ Realizable h.e.claim.limit p (some .debtor) h.cash := by
  simp only [History.permitted,picked,Bool.and_eq_true,beq_iff_eq,collection_iff]



inductive Outcome where
  | incompatible
  | unchosen
  | refund
  | noAct
  | unproved
  | invalidForm
  | partialFiling
  | pending
  | partialReceipt (paid limit : Nat)
  | due (debtor creditor face rest : Nat)
  deriving Repr, DecidableEq

def event (a : Evidence) (v : FilingReview.Report) (r : FilingReview.Reading)
    (n : Nat) : Except Outcome Nat :=
  match r with
  | .filing1239 =>
    if a = .yes then
      if v.fullFiling .checkBalance n then .ok n
      else if v.validFiling .checkBalance = some true then .error .partialFiling
      else .error .invalidForm
    else if a = .no then .error .noAct else .error .unproved
  | .receipt1238 =>
    if v.received = 0 then .error .pending
    else if v.received = n then .ok n else .error (.partialReceipt v.received n)
  | .firstReceipt => if v.received = 0 then .error .pending else .ok n
  | .proportional => if v.received = 0 then .error .pending else .ok v.received
  | .fullReceipt => if 0 < v.received ∧ v.received = n then .ok n else .error .pending

theorem event_iff (a : Evidence) (v : FilingReview.Report) (r : FilingReview.Reading)
    (n m : Nat) :
    event a v r n=.ok m ↔ (r=.filing1239 → a=.yes) ∧ Cause v r n m := by
  cases r with
  | filing1239 =>
    simp only [event,Cause,FilingReview.Report.fullFiling,List.any_eq_true,Bool.and_eq_true,
      beq_iff_eq, forall_const]
    by_cases y : a=.yes
    · rw [if_pos y]
      split
      · rename_i f
        simp only [Except.ok.injEq,y,f,true_and,and_true]
        exact eq_comm
      · rename_i f
        split <;> simp [f]
    · rw [if_neg y]
      split <;> simp [y]
  | _ =>
    simp only [event,Cause] <;> split <;>
      simp_all [Nat.pos_iff_ne_zero,eq_comm,and_assoc,and_comm,and_left_comm] <;>
      split <;> simp_all [eq_comm]

theorem errorNotDue (a : Evidence) (v : FilingReview.Report) (r : FilingReview.Reading)
    (n d k m u : Nat) :
    event a v r n ≠ .error (.due d k m u) := by
  cases r <;> simp only [event] <;> repeat' first | split | exact nofun

def assess (h : History) (q : Plan) (p : Rights) : Outcome :=
  if h.permitted q.election p then
    match h.pick q.election with
    | some .repeatRegress =>
      match event h.e.act h.file q.trigger h.e.claim.limit with
      | .ok n => if h.returned ≤ n then
          .due h.e.claim.debtor h.file.creditor n (n-h.returned) else .incompatible
      | .error a => if h.returned = 0 then a else .incompatible
    | none => if h.returned = 0 then .unchosen else .incompatible
    | some .refund => if h.returned = 0 then .refund else .incompatible
    | _ => .incompatible
  else .incompatible



structure Row where
  facts : Facts
  rights : Rights
  result : Outcome
  deriving Repr, DecidableEq

def rows (h : History) (q : Plan) : List Row :=
  if h.e.act = .conflict then [] else
  (worlds h.e.file).map fun w =>
    let p := decideRights q.notice w
    ⟨w,p,assess h q p⟩

theorem rows_iff (h : History) (q : Plan) (w : Facts) (p : Rights) (a : Outcome) :
    ⟨w,p,a⟩ ∈ rows h q ↔ h.e.act ≠ .conflict ∧ Extends h.e.file w ∧
      MayClaim q.notice w p ∧ assess h q p = a := by
  by_cases b : h.e.act=.conflict
  · simp [rows,b]
  · simp only [rows,if_neg b,List.mem_map,Row.mk.injEq,worlds_iff,← rights_iff]
    constructor
    · rintro ⟨_,hw,rfl,rfl,rfl⟩
      exact ⟨b,hw,rfl,rfl⟩
    · rintro ⟨_,hw,rfl,rfl⟩
      exact ⟨_,hw,rfl,rfl,rfl⟩

end Dogma.Repeat.Common
