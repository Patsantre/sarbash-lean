import Dogma.AfterBurden





set_option autoImplicit false
namespace Dogma.Guarantee.Main.AfterBurden
open Initiative (Outlay)

structure Events where
  filing : Option Moment := none
  fee : Option (Item Outlay) := none
  back : Option (Item Refund) := none
  recovery : Option (Item Refund) := none

structure History where
  opening : Opening
  position : Position
  events : Events := {}
  finding : Option Breach := none
  rule : Option Rule := none
  funding : Option Funding := none

def visible {α : Type} (p : α → Bool) (x : Option α) : Option α :=
  x.bind fun a => if p a then some a else none

theorem visible_iff {α : Type} (p : α → Bool) (x : Option α) (a : α) :
    visible p x = some a ↔ x = some a ∧ p a = true := by
  cases x with
  | none => simp [visible]
  | some b =>
    by_cases e : b = a
    · subst b
      cases u : p a <;> simp [visible,u]
    · cases u : p b <;> simp [visible,u,e]

def receipts (t : Moment) :=
  visible (fun b : Item Refund => b.what.received && b.time.through t)

def window (e : Events) (t : Moment) : Events :=
  ⟨visible (fun s : Moment => s.through t) e.filing,
   visible (fun f : Item Outlay => f.what.paid && f.time.through t) e.fee,
   receipts t e.back, receipts t e.recovery⟩

theorem window_iff (e t s f b r) :
    ((window e t).filing = some s ↔ e.filing = some s ∧ s.through t = true) ∧
    ((window e t).fee = some f ↔ e.fee = some f ∧ f.what.paid = true ∧ f.time.through t = true) ∧
    ((window e t).back = some b ↔ e.back = some b ∧ b.what.received = true ∧ b.time.through t = true) ∧
    ((window e t).recovery = some r ↔ e.recovery = some r ∧ r.what.received = true ∧
      r.time.through t = true) := by
  simp [window, receipts, visible_iff]


def ids (o : Opening) (a : Position) (w : Events) :=
  EventKeys.opt w.recovery ++ EventKeys.opt w.fee ++
  [o.claim.uid,o.payment.uid] ++ EventKeys.opt w.back ++ [a.uid]

def feeOK (o : Opening) (a : Position) (t : Moment) (s : Option Moment) (f : Item Outlay) :=
  f.what.motion == a.uid && f.deal == a.contract && f.what.byWhom == a.claimant &&
  f.what.asset == o.payment.what.asset && f.what.paid && decide (0 < f.what.amount) &&
  o.payment.time.earlier f.time && f.time.through t && s.all (fun u => f.time.through u)

def Fee (o : Opening) (a : Position) (t : Moment) (s : Option Moment) (f : Item Outlay) :=
  f.what.motion = a.uid ∧ f.deal = a.contract ∧ f.what.byWhom = a.claimant ∧
  f.what.asset = o.payment.what.asset ∧ f.what.paid = true ∧ 0 < f.what.amount ∧
  o.payment.time.earlier f.time = true ∧ f.time.through t = true ∧
  ∀ u, s = some u → f.time.through u = true

theorem all_iff {α : Type} (x : Option α) (p : α → Bool) :
    x.all p = true ↔ ∀ a, x = some a → p a = true := by
  cases x <;> simp [Option.all]

theorem any_iff {α : Type} (x : Option α) (p : α → Bool) :
    x.any p = true ↔ ∃ a, x = some a ∧ p a = true := by
  cases x <;> simp [Option.any]

theorem fee_iff (o a t s f) : feeOK o a t s f = true ↔ Fee o a t s f := by
  simp only [feeOK, Fee, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all_iff, and_assoc]

def returnOK (o : Opening) (t : Moment) (b r : Item Refund) :=
  r.deal == o.debt.deal && r.what.payment == b.uid &&
  r.what.fromParty == o.payment.what.beneficiary && r.what.toParty == b.what.fromParty &&
  r.what.asset == b.what.asset && r.what.received &&
  b.time.earlier r.time && r.time.through t &&
  decide (0 < r.what.amount ∧ r.what.amount ≤ b.what.amount)

def Returned (o : Opening) (t : Moment) (b r : Item Refund) :=
  r.deal = o.debt.deal ∧ r.what.payment = b.uid ∧
  r.what.fromParty = o.payment.what.beneficiary ∧ r.what.toParty = b.what.fromParty ∧
  r.what.asset = b.what.asset ∧ r.what.received = true ∧
  b.time.earlier r.time = true ∧ r.time.through t = true ∧
  0 < r.what.amount ∧ r.what.amount ≤ b.what.amount

theorem return_iff (o t b r) : returnOK o t b r = true ↔ Returned o t b r := by
  simp [returnOK, Returned, and_assoc]


def backOK (o : Opening) (t : Moment) (b : Item Refund) :=
  reimbursed (course o b t .unjustifiedCall)

theorem back_independent (o t b v) :
    backOK o t b = reimbursed (course o b t v) := rfl

def check (o : Opening) (a : Position) (t : Moment) (w : Events) :=
  paid o t && addresses o a && a.payment == o.payment.uid && EventKeys.distinct (ids o a w) &&
  w.filing.all (fun s => filed o a s t) && w.fee.all (feeOK o a t w.filing) &&
  w.back.all (backOK o t) &&
  w.recovery.all (fun r => w.back.any (fun b => returnOK o t b r))

def Valid (o : Opening) (a : Position) (t : Moment) (w : Events) :=
  Paid o t ∧ Addresses o a ∧ a.payment = o.payment.uid ∧ EventKeys.Unique (ids o a w) ∧
  (∀ s, w.filing = some s → filed o a s t = true) ∧
  (∀ f, w.fee = some f → Fee o a t w.filing f) ∧
  (∀ b, w.back = some b → backOK o t b = true) ∧
  (∀ r, w.recovery = some r → ∃ b, w.back = some b ∧ Returned o t b r)

theorem check_iff (o a t w) : check o a t w = true ↔ Valid o a t w := by
  simp only [check, Valid, Bool.and_eq_true, paid_iff, addresses_iff, beq_iff_eq,
    EventKeys.distinct_iff, all_iff, any_iff, fee_iff, return_iff, and_assoc]

def amount (x : Option (Item Refund)) := (x.map (·.what.amount)).getD 0
def expense (w : Events) := (w.fee.map (·.what.amount)).getD 0

theorem bounds {o a t w} (h : Valid o a t w) :
    amount w.recovery ≤ amount w.back ∧ amount w.back ≤ o.payment.what.units := by
  obtain ⟨_,_,_,_,_,_,back,ret⟩ := h
  constructor
  · cases k : w.recovery with
    | none => exact Nat.zero_le _
    | some r =>
      obtain ⟨b,e,_,_,_,_,_,_,_,_,_,le⟩ := ret r k
      rw [e]
      exact le
  · cases k : w.back with
    | none => exact Nat.zero_le _
    | some b =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,le⟩ := (reimbursed_iff _).mp (back b k)
      exact le

theorem expense_iff {o a t w} (h : Valid o a t w) :
    0 < expense w ↔ ∃ f, w.fee = some f ∧ Fee o a t w.filing f := by
  obtain ⟨_,_,_,_,_,fees,_⟩ := h
  cases e : w.fee with
  | none => simp [expense,e]
  | some f =>
    have u := fees f e
    obtain ⟨_,_,_,_,_,p,_⟩ := fees f e
    exact ⟨fun _ => ⟨f,rfl,u⟩,fun _ => by simpa [expense,e] using p⟩



def ceiling (h : History) (t : Moment) (w : Events) : Option Nat := do
  let b ← w.back
  let v ← h.finding
  let r ← h.rule
  let x := course h.opening b t v
  if belongs x && reimbursed x && applicable x (motion h.position b t).what r then
    some (min r.available b.what.amount - amount w.recovery)
  else none

def finance (h : History) (w : Events) : Option Nat := do
  let b ← w.back
  let f ← h.funding
  if f.refund == b.uid && f.principal == b.what.fromParty then some (extra f) else none

structure Report where
  transfer : Shift
  retained : Bool
  defense : Bool
  filing : Option Moment
  initiation : Nat
  bank : Nat
  covered : Nat
  recovered : Nat
  remaining : Nat
  financing : Option Nat
  available : Option Nat
  deriving DecidableEq, Repr

def compute (h : History) (t : Moment) (w : Events) : Report :=
  let o := h.opening
  ⟨⟨o.debt.debtor,o.debt.creditor,o.payment.time⟩,kept o h.position,mayDefend o h.position t,
   w.filing,expense w,o.payment.what.units - amount w.back,amount w.back,amount w.recovery,
   amount w.back - amount w.recovery,finance h w,ceiling h t w⟩

def evaluate (h : History) (t : Moment) : Option Report :=
  let w := window h.events t
  if check h.opening h.position t w then some (compute h t w) else none

theorem evaluation (h t z) : evaluate h t = some z ↔
    Valid h.opening h.position t (window h.events t) ∧ z = compute h t (window h.events t) := by
  simp only [evaluate]
  split
  · next v => simp [← check_iff,v,eq_comm]
  · next v => simp [← check_iff,v]


theorem conservation {h t z} (p : evaluate h t = some z) :
    z.bank + z.covered = h.opening.payment.what.units ∧
    z.recovered + z.remaining = z.covered ∧
    z.bank + z.recovered + z.remaining = h.opening.payment.what.units ∧
    z.remaining + z.initiation + z.recovered = z.covered + z.initiation := by
  obtain ⟨v,rfl⟩ := (evaluation ..).mp p
  obtain ⟨b,c⟩ := bounds v
  simp only [compute]
  omega

theorem linked {o a t w b} (v : Valid o a t w) (hb : w.back = some b) :
    belongs (course o b t .unjustifiedCall) = true ∧ backOK o t b = true := by
  obtain ⟨p,_,_,idsOk,_,_,ok,_⟩ := v
  have notCall : o.claim.uid ≠ b.uid := by
    have d := (EventKeys.distinct_iff _).mpr idsOk
    cases r : w.recovery <;> cases f : w.fee <;>
      simp [ids, EventKeys.opt, hb, r, f, EventKeys.distinct] at d <;>
      intro e <;> simp [e] at d
  exact ⟨((old_domain (course o b t .unjustifiedCall)).mpr ⟨p,rfl,notCall⟩).1,ok b hb⟩

def Authorized (h : History) (w : Events) (n : Nat) :=
  ∃ b r, w.back = some b ∧ h.finding = some Breach.unjustifiedCall ∧ h.rule = some r ∧
    r.kind = h.opening.kind ∧ r.breach = .unjustifiedCall ∧ r.relief = h.position.relief ∧
    n = min r.available b.what.amount - amount w.recovery

theorem ceiling_iff {h : History} {t w} (v : Valid h.opening h.position t w) (n : Nat) :
    ceiling h t w = some n ↔ Authorized h w n := by
  cases hb : w.back with
  | none => simp [ceiling, Authorized, hb]
  | some b =>
    obtain ⟨law,back⟩ := linked v hb
    obtain ⟨d,k,p,q⟩ := v.2.1
    cases hu : h.finding with
    | none => simp [ceiling, Authorized, hb, hu]
    | some u =>
      cases hr : h.rule with
      | none => simp [ceiling, Authorized, hb, hu, hr]
      | some r =>
        cases u with
        | lateDelivery =>
          have no : belongs (course h.opening b t .lateDelivery) = false := by
            simp [belongs, course]
          simp [ceiling, Authorized, hb, hu, hr, no]
        | unjustifiedCall =>
          unfold backOK at back
          simp [ceiling, Authorized, hb, hu, hr, law, back, rule_iff,
            motion, d, k, p, q, and_assoc]
          simp [course,eq_comm]

def Financed (h : History) (w : Events) (n : Nat) :=
  ∃ b f, w.back = some b ∧ h.funding = some f ∧ f.refund = b.uid ∧
    f.principal = b.what.fromParty ∧ n = extra f

theorem finance_iff (h w n) : finance h w = some n ↔ Financed h w n := by
  cases hb : w.back <;> cases hf : h.funding <;>
    simp [finance, Financed, hb, hf, and_assoc]
  intros
  exact eq_comm



structure Describes (h : History) (t : Moment) (w : Events) (z : Report) : Prop where
  shift : z.transfer = ⟨h.opening.g.parties.principal,h.opening.payment.what.beneficiary,
    h.opening.payment.time⟩
  kept : z.retained = true ↔ h.position.plea.source = .main ∧ h.position.plea.principalPlea = true
  may : z.defense = true ↔ z.retained = true ∧ h.position.disputes = true
  filing : z.filing = w.filing
  fee : z.initiation = expense w
  back : z.covered = amount w.back
  refund : z.recovered = amount w.recovery
  bank : z.bank + z.covered = h.opening.payment.what.units
  principal : z.recovered + z.remaining = z.covered
  funding : ∀ n, z.financing = some n ↔ Financed h w n
  limit : ∀ n, z.available = some n ↔ Authorized h w n
  time : z.transfer.since.through t = true

private theorem sameNat (x y : Option Nat) (e : ∀ n, x = some n ↔ y = some n) : x = y := by
  cases x with
  | some n => exact ((e n).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some n => exact (e n).mpr rfl

private theorem sameBool (x y : Bool) (e : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

theorem describes_iff {h : History} {t w} (v : Valid h.opening h.position t w) (z : Report) :
    Describes h t w z ↔ z = compute h t w := by
  obtain ⟨a,_,_,b,_,time,_⟩ := payment_parties v.1
  have keptEq : kept h.opening h.position = true ↔ h.position.plea.source = .main ∧
      h.position.plea.principalPlea = true := by rw [kept_iff, and_iff_right v.2.1]
  have mayEq : mayDefend h.opening h.position t = true ↔
      kept h.opening h.position = true ∧ h.position.disputes = true := by
    simp [mayDefend, (paid_iff ..).mpr v.1, v.2.2.1]
  constructor
  · intro d
    have k := sameBool _ _ (d.kept.trans keptEq.symm)
    have m := d.may
    rw [k] at m
    have y := sameBool _ _ (m.trans mayEq.symm)
    have f := sameNat _ _ (fun n => (d.funding n).trans (finance_iff h w n).symm)
    have l := sameNat _ _ (fun n => (d.limit n).trans (ceiling_iff v n).symm)
    have bank : z.bank = h.opening.payment.what.units - amount w.back := by
      have u := d.bank
      rw [d.back] at u
      omega
    have left : z.remaining = amount w.back - amount w.recovery := by
      have u := d.principal
      rw [d.back,d.refund] at u
      omega
    change Report.mk z.transfer z.retained z.defense z.filing z.initiation z.bank z.covered
      z.recovered z.remaining z.financing z.available = _
    rw [d.shift,k,y,d.filing,d.fee,bank,d.back,d.refund,left,f,l,b,← a]
    rfl
  · rintro rfl
    obtain ⟨u,j⟩ := bounds v
    exact ⟨by simp [compute,a,b],keptEq,mayEq,rfl,rfl,rfl,rfl,
      by simp only [compute]; omega,by simp only [compute]; omega,
      finance_iff h w,ceiling_iff v,time⟩

theorem report_iff (h t z) : evaluate h t = some z ↔
    Valid h.opening h.position t (window h.events t) ∧ Describes h t (window h.events t) z := by
  rw [evaluation]
  exact and_congr_right fun v => (describes_iff v z).symm




def maySeek (z : Report) (n : Nat) :=
  z.defense && z.available.any (fun cap => decide (0 < n ∧ n ≤ cap))

theorem seek_iff {h t z} (ok : evaluate h t = some z) (n : Nat) :
    maySeek z n = true ↔ Opportunity h.opening h.position t ∧ 0 < n ∧
      ∃ b r, (window h.events t).back = some b ∧ h.finding = some Breach.unjustifiedCall ∧
        h.rule = some r ∧ r.kind = h.opening.kind ∧ r.breach = .unjustifiedCall ∧
        r.relief = h.position.relief ∧ n + z.recovered ≤ b.what.amount ∧
        n + z.recovered ≤ r.available := by
  obtain ⟨v,d⟩ := (report_iff ..).mp ok
  have e : z.defense = true ↔ Opportunity h.opening h.position t := by
    simp only [d.may,d.kept,Opportunity,v.1,v.2.1,v.2.2.1,true_and,and_assoc]
  simp only [maySeek, Bool.and_eq_true, e, any_iff, d.limit, Authorized, decide_eq_true_eq, d.refund]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,⟨b,r,i,j,k,l,m,p,rfl⟩,pos,u⟩
    exact ⟨pos,b,r,i,j,k,l,m,p,by omega,by omega⟩
  · rintro ⟨pos,b,r,i,j,k,l,m,p,u,q⟩
    exact ⟨_,⟨b,r,i,j,k,l,m,p,rfl⟩,pos,by omega⟩



def burden (z : Report) := z.remaining + z.initiation
def includingFinance (z : Report) := z.financing.map (burden z + ·)

theorem change {h k t u x y} (p : evaluate h t = some x) (q : evaluate k u = some y)
    (same : x.covered = y.covered) :
    (burden y < burden x ↔ y.initiation + x.recovered < x.initiation + y.recovered) ∧
    (burden y = burden x ↔ y.initiation + x.recovered = x.initiation + y.recovered) ∧
    (x.initiation = y.initiation → x.recovered = 0 → burden y + y.recovered = burden x) := by
  have a := (conservation p).2.1
  have b := (conservation q).2.1
  unfold burden
  omega



theorem unchanged {h k t x y} (p : evaluate h t = some x) (q : evaluate k t = some y)
    (o : h.opening = k.opening) (b : h.events.back = k.events.back)
    (f : h.events.fee = k.events.fee) (r : h.events.recovery = k.events.recovery) :
    x.transfer = y.transfer ∧ x.bank = y.bank ∧ x.remaining = y.remaining ∧
    x.initiation = y.initiation ∧ burden x = burden y := by
  obtain ⟨_,rfl⟩ := (evaluation ..).mp p
  obtain ⟨_,rfl⟩ := (evaluation ..).mp q
  simp [burden, compute, expense, window, o, b, f, r]

end Dogma.Guarantee.Main.AfterBurden
