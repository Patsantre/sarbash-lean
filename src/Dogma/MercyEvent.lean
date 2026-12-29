import Dogma.MercyEventBasis



set_option autoImplicit false
namespace Dogma.MercyEvent
open Forfeit Forfeit.Law.File Forfeit.Law.File.Fine Forfeit.Court
open Forfeit.Court.Bench (Claim)

inductive Meaning where | total | rest deriving Repr, DecidableEq




structure Proposal where
  id : Key
  penalty : Key
  signed : Moment
  offer : Writing.Offer
  meaning : Meaning

def target (a : Proposal) := a.offer.tariff.fine

def addressed (h : History) (a : Proposal) :=
  let d := a.offer.debtor
  a.penalty == h.claim.penalty && a.offer.other && Writing.samePaper a.offer &&
    Writing.agreed {a.offer with debtor:={d with accepts:=true}} h.claim.principal .delay &&
    decide (0<target a ∧ target a<h.claim.original) &&
    a.offer.tariff.dailyBps == 0 && a.offer.tariff.totalCap.isNone

def Addressed (h : History) (a : Proposal) :=
  a.penalty=h.claim.penalty ∧ a.offer.other=true ∧
  (a.offer.separate=true ∨ a.offer.main=a.offer.form) ∧
  a.offer.debtor.byWhom=h.claim.principal.debtor ∧
  a.offer.creditor.byWhom=h.claim.principal.creditor ∧
  a.offer.creditor.accepts=true ∧ (h.claim.principal,Trigger.delay) ∈ a.offer.subject ∧
  0<target a ∧ target a<h.claim.original ∧
  a.offer.tariff.dailyBps=0 ∧ a.offer.tariff.totalCap=none

theorem addressed_iff (h a) : addressed h a=true ↔ Addressed h a := by
  cases k : a.offer.tariff.totalCap <;> simp [addressed,Addressed,Writing.agreed,Writing.samePaper,and_assoc,k]



def revised (c : Claim) (a : Proposal) : Page :=
  {c.page with papers:={c.page.papers with draft:=some a.offer,proof:=.established,active:=a.signed}}

def price : Option Decision → Option Nat
  | some (.owed n) => some n
  | _ => none

theorem price_iff (x n) : price (unanimous x)=some n ↔
    fileRows x≠[] ∧ ∀ r ∈ fileRows x, ∃ q, present x r=some q ∧ q ∈ options x ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text x.incident.file x.asOf)=.yes ∧
      q.title.chosen.tariff.fine=n := by
  rw [← Forfeit.Law.File.Fine.exact]
  cases unanimous x with
  | none => simp [price]
  | some k => cases k <;> simp [price]

def advance (h : History) (a : Proposal) :=
  if a.meaning == .total && a.offer.debtor.accepts &&
      h.claim.page.papers.active.earlier a.signed && a.signed.earlier h.claim.missed &&
      h.payments.all (fun e => e.uid != a.id) then
    (price (unanimous (revised h.claim a))).bind fun n => close h (.advance a.signed) n 0 0
  else none

def Before (h : History) (a : Proposal) (z : Report) :=
  a.meaning=.total ∧ a.offer.debtor.accepts=true ∧
  h.claim.page.papers.active.earlier a.signed=true ∧ a.signed.earlier h.claim.missed=true ∧
  (∀ e ∈ h.payments, e.uid≠a.id) ∧
  ∃ n, (fileRows (revised h.claim a)≠[] ∧
    ∀ r ∈ fileRows (revised h.claim a), item (revised h.claim a) r=some (.owed n)) ∧
    Balance h (.advance a.signed) n 0 0 z

theorem advance_iff (h a z) : advance h a=some z ↔ Before h a z := by
  have eq (x n) : price (unanimous x)=some n ↔ unanimous x=some (.owed n) :=
    (price_iff ..).trans (Forfeit.Law.File.Fine.exact ..).symm
  simp only [advance,Before,Defects.if_result,Bool.and_eq_true,beq_iff_eq,
    Option.bind_eq_some,eq,allRows,close_iff,List.all_eq_true,bne_iff_ne,and_assoc]

def after (h : History) (a : Proposal) :=
  if h.claim.missed.earlier a.signed && a.signed.through (cut h) && prior h a.id a.signed then
    let n := h.claim.original
    if !a.offer.debtor.accepts then close h (.refused a.signed) n 0 0
    else match a.meaning with
      | .total => close h (.total a.signed) n (n-target a) 0
      | .rest => if paid h+target a<n then close h (.rest a.signed) n (n-(paid h+target a)) 0
                 else none
  else none

def Later (h : History) (a : Proposal) (z : Report) :=
  h.claim.missed.earlier a.signed=true ∧ a.signed.through (cut h)=true ∧
  (∀ e ∈ h.payments, e.uid≠a.id ∧ e.time.earlier a.signed=true) ∧
  ((a.offer.debtor.accepts=false ∧ Balance h (.refused a.signed) h.claim.original 0 0 z) ∨
   (a.offer.debtor.accepts=true ∧ a.meaning=.total ∧
      Balance h (.total a.signed) h.claim.original (h.claim.original-target a) 0 z) ∨
   (a.offer.debtor.accepts=true ∧ a.meaning=.rest ∧ paid h+target a<h.claim.original ∧
      Balance h (.rest a.signed) h.claim.original (h.claim.original-(paid h+target a)) 0 z))

theorem after_iff (h a z) : after h a=some z ↔ Later h a z := by
  cases i : a.offer.debtor.accepts <;> cases m : a.meaning <;>
    simp [after,Later,Defects.if_result,prior_iff,i,m,close_iff,and_assoc]

def negotiate (h : History) (a : Proposal) :=
  if addressed h a then
    if a.signed.earlier h.claim.missed then advance h a else after h a
  else none

theorem negotiate_iff (h a z) : negotiate h a=some z ↔
    Addressed h a ∧ (Before h a z ∨ Later h a z) := by
  rw [negotiate,Defects.if_result,addressed_iff]
  apply and_congr_right
  intro _
  split
  · next e =>
    have no : ¬ Later h a z := by
      intro l
      have loop := Moment.trans e l.1
      simp [Moment.before_iff] at loop
    simp only [advance_iff,no,or_false]
  · next e =>
    have no : ¬ Before h a z := fun b => e b.2.2.2.1
    simp only [after_iff,no,false_or]



def bargain (h : History) (p : Mercy.Pact) (xs : List Mercy.Interest) :=
  if h.claim.missed.earlier p.signed && prior h p.id p.signed &&
      decide (paid h+p.remission<h.claim.original) then
    if Mercy.agrees .contract p (fee h) (cut h) xs then
      close h (.pact p.signed) h.claim.original 0 p.remission
    else if !p.debtorYes && Mercy.agrees .contract {p with debtorYes:=true} (fee h) (cut h) xs
      then close h (.refused p.signed) h.claim.original 0 0 else none
  else none

def Signed (h : History) (p : Mercy.Pact) (xs : List Mercy.Interest) (z : Report) :=
  h.claim.missed.earlier p.signed=true ∧
  (∀ e ∈ h.payments, e.uid≠p.id ∧ e.time.earlier p.signed=true) ∧
  paid h+p.remission<h.claim.original ∧
  ((Mercy.Agreement .contract p (fee h) (cut h) xs ∧
      Balance h (.pact p.signed) h.claim.original 0 p.remission z) ∨
   (p.debtorYes=false ∧ Mercy.Agreement .contract {p with debtorYes:=true} (fee h) (cut h) xs ∧
      Balance h (.refused p.signed) h.claim.original 0 0 z))

theorem bargain_iff (h p xs z) : bargain h p xs=some z ↔ Signed h p xs z := by
  simp only [bargain,Defects.if_result,Signed,Bool.and_eq_true,prior_iff,decide_eq_true_eq,
    ← Mercy.agreement,← close_iff,and_assoc]
  cases i : p.debtorYes with
  | false =>
    have no : Mercy.agrees .contract p (fee h) (cut h) xs=false := by simp [Mercy.agrees,i]
    simp [no,i,Defects.if_result,and_assoc]
  | true => simp [i,Defects.if_result]

theorem noEarlyPact (h p xs) (t : p.signed.through h.claim.missed=true) :
    bargain h p xs=none := by
  have no : h.claim.missed.earlier p.signed≠true := by
    intro k
    rw [Moment.through_iff] at t
    rw [Moment.before_iff] at k
    omega
  simp [bargain,no]

open Forgiveness (Finding)

def portion (h : History) (a : Book.PartialNotice) := {fee h with units:=a.amount}

def postal (h : History) (a : Book.PartialNotice) :=
  let m := a.paper.message
  a.title == fee h && h.claim.missed.earlier m.time && m.time.through (cut h) &&
  prior h m.uid m.time && decide (0<a.amount ∧ paid h+a.amount<h.claim.original) &&
  h.payments.all fun e => a.paper.mailed.all fun r => e.uid != r.uid

def Postal (h : History) (a : Book.PartialNotice) :=
  a.title=fee h ∧ h.claim.missed.earlier a.paper.message.time=true ∧
  a.paper.message.time.through (cut h)=true ∧
  (∀ e ∈ h.payments, e.uid≠a.paper.message.uid ∧ e.time.earlier a.paper.message.time=true) ∧
  0<a.amount ∧ paid h+a.amount<h.claim.original ∧
  ∀ e ∈ h.payments, ∀ r ∈ a.paper.mailed, e.uid≠r.uid

theorem postal_iff (h a) : postal h a=true ↔ Postal h a := by
  simp [postal,Postal,prior_iff,List.all_eq_true,and_assoc]

def Observed (b : Bond) (f : Forgiveness.File) (k : Moment) : Finding → Prop
  | .discharged t => Forgiveness.Effective b f k t
  | .unreceived => Forgiveness.proper b f k=true ∧
      (∀ t, f.delivery=some t → t.through k=false)
  | .rightsHarmed => Forgiveness.proper b f k=true ∧
      (∃ t, f.delivery=some t ∧ t.through k=true) ∧ f.message.what.harmsRights=true
  | .objected => Forgiveness.proper b f k=true ∧
      (∃ t, f.delivery=some t ∧ t.through k=true) ∧ f.message.what.harmsRights=false ∧
      Forgiveness.Timely b f k
  | .pending t => Forgiveness.proper b f k=true ∧ f.delivery=some t ∧ t.through k=true ∧
      f.message.what.harmsRights=false ∧ ¬ Forgiveness.Timely b f k ∧ f.limit.earlier k=false

theorem observed_iff (b f k r) : Forgiveness.review b f k=some r ↔ Observed b f k r := by
  cases r with
  | discharged t => exact Forgiveness.review_iff ..
  | _ =>
    cases p : Forgiveness.proper b f k <;> cases d : f.delivery with
    | none => simp [Forgiveness.review,Observed,p,d]
    | some t =>
      cases a : t.through k <;> cases g : f.message.what.harmsRights <;>
        cases m : Forgiveness.objects b f k <;> cases l : f.limit.earlier k <;>
        simp [Forgiveness.review,Observed,Forgiveness.inspect,p,d,a,g,m,l,←Forgiveness.objects_iff]
        <;> (intro e; subst e; assumption)

def letterWay : Finding → Way
  | .discharged t => .silent t
  | .objected => .opposed
  | .pending t => .pending t
  | .unreceived => .undelivered
  | .rightsHarmed => .harmed

def forgiven (a : Book.PartialNotice) : Finding → Nat
  | .discharged _ => a.amount
  | _ => 0

def notify (h : History) (a : Book.PartialNotice) :=
  if postal h a then
    (Forgiveness.review (portion h a) a.paper (cut h)).bind fun r =>
      close h (letterWay r) h.claim.original 0 (forgiven a r)
  else none

def Letter (h : History) (a : Book.PartialNotice) (z : Report) :=
  Postal h a ∧ ∃ r, Observed (portion h a) a.paper (cut h) r ∧
    Balance h (letterWay r) h.claim.original 0 (forgiven a r) z

theorem notify_iff (h a z) : notify h a=some z ↔ Letter h a z := by
  simp only [notify,Letter,Defects.if_result,postal_iff,Option.bind_eq_some,observed_iff,close_iff]

inductive Event where
  | amount (a : Proposal)
  | express (p : Mercy.Pact) (rights : List Mercy.Interest)
  | notice (a : Book.PartialNotice)



def evaluate (h : History) (x : Event) :=
  if valid h then match x with
    | .amount a => negotiate h a
    | .express p xs => bargain h p xs
    | .notice a => notify h a
  else none

def Permitted (h : History) (x : Event) (z : Report) :=
  Ready h ∧ match x with
    | .amount a => Addressed h a ∧ (Before h a z ∨ Later h a z)
    | .express p xs => Signed h p xs z
    | .notice a => Letter h a z

theorem evaluate_iff (h x z) : evaluate h x=some z ↔ Permitted h x z := by
  cases x <;> simp only [evaluate,Permitted,Defects.if_result,valid_iff,negotiate_iff,
    bargain_iff,notify_iff]

end Dogma.MercyEvent
