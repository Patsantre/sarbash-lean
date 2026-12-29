import Dogma.OfferScaleReading
import Dogma.DefaultTime




set_option autoImplicit false

namespace Dogma.OfferScale

structure Reply where
  debt : Key
  delivery : Key
  creditor : Person
  debtor : Person
  refused : Bool
  deriving Repr, DecidableEq




structure Input where
  debt : Bond
  places : List Standard.Rule
  dueDay : Nat
  paid : List (Item Delivery)
  offer : Quality.Event
  mandates : List Recipient.Mandate
  minimum : Nat
  sample : Quality.Sample.Proof
  options : List Quality.Sample.Result
  reply : Item Reply
  ready : Bool
  cut : Moment
  cured : Option Moment
  deriving Repr, DecidableEq



def block (x : Input) : DefaultTime.Block :=
  ⟨x.reply.what.debt, x.reply.deal, x.reply.what.creditor, x.reply.what.debtor,
    x.reply.time, x.cured, .refusal x.offer (x.offer.act.time.day == x.dueDay)⟩

def scene (x : Input) : DefaultTime.Case :=
  ⟨x.debt, x.places, x.cut, x.paid, if x.reply.what.refused then [block x] else [],
    x.ready, false⟩

def rest (x : Input) := DefaultTime.remaining (scene x) x.offer.act.time
def recipients (x : Input) := file (rest x) x.mandates



def asOf (x : Input) := if x.reply.time.through x.cut then x.reply.time else x.cut
def standard (x : Input) : Quality.Order := ⟨rest x, x.offer.act.time, x.places⟩
def score (x : Input) :=
  quality (standard x) x.minimum x.options x.offer (asOf x) x.sample



def terms (x : Input) : Quality.Order :=
  ⟨Recipient.towards (recipients x) x.offer.act, x.reply.time, x.places⟩

def goods : Object → Bool
  | .thing _ => true
  | _ => false

def history (x : Input) :=
  goods x.debt.object && x.debt.creditor != x.debt.debtor &&
    x.offer.act.what.recipient != x.debt.debtor &&
    x.offer.act.time.day == x.dueDay && x.offer.act.time.through x.cut &&
    Trace.ordered (x.paid ++ [x.offer.act]) &&
    x.paid.all (fun p => x.debt.direct p && p.uid != x.sample.uid)

def answerFor (x : Input) :=
  x.offer.act.time.earlier x.reply.time && x.reply.what.delivery == x.offer.act.uid && x.reply.uid != x.offer.act.uid &&
    x.reply.uid != x.sample.uid && x.paid.all (fun p => p.uid != x.reply.uid)

def refusal (x : Input) :=
  x.reply.what.refused && answerFor x && !x.offer.received &&
    DefaultTime.active x.debt x.cut (block x)

def ground (x : Input) :=
  refusal x && x.ready && DefaultTime.openDebt (scene x)



def assess (ok : Bool) (r : Quality.Report) (q : Evidence) : Evidence :=
  if ok && r.partiesObject && r.quantity && r.time then
    if r.place == .yes then q else if q == .no then .no else r.place
  else .no

structure TraceResult where
  quality : Evidence
  authorized : Bool
  inspection : Quality.Report
  proper : Evidence
  refused : Bool
  late : Evidence
  remaining : Nat
  deriving Repr, DecidableEq

def run (x : Input) : TraceResult :=
  let q := score x
  let a := Recipient.arrives (recipients x) x.offer.act
  let r := Quality.inspect .alternative (terms x) x.offer
  let p := assess (history x && a) r q
  ⟨q, a, r, p, refusal x, if ground x then p else .no, (rest x).units⟩




def History (x : Input) :=
  (∃ k, x.debt.object = .thing k) ∧ x.debt.creditor ≠ x.debt.debtor ∧
    x.offer.act.what.recipient ≠ x.debt.debtor ∧
    x.offer.act.time.day = x.dueDay ∧ x.offer.act.time.through x.cut = true ∧
    Trace.Admissible (x.paid ++ [x.offer.act]) ∧
    ∀ p ∈ x.paid, Qualifies x.debt p ∧ p.uid ≠ x.sample.uid

def Whole (x : Input) :=
  x.offer.act.deal = x.debt.deal ∧ x.offer.act.what.forKey = x.debt.key ∧
    x.debt.debtor = x.offer.act.what.giver ∧ x.debt.conduct = .doAct ∧
    x.debt.object = x.offer.act.what.object ∧ 0 < x.offer.act.what.units ∧
    (∃ n, Received x.debt x.offer.act.time x.paid n ∧
      x.offer.act.what.units = x.debt.units - n) ∧
    x.offer.act.time.through x.reply.time = true ∧
    Standard.Allowed .alternative x.places x.offer.place

def Measured (x : Input) :=
  Quality.Sample.Linked x.offer (asOf x) x.sample ∧ x.minimum ≤ x.sample.what.reading

def Proper (x : Input) :=
  History x ∧ Authorized x.debt x.mandates x.offer.act ∧ Whole x ∧ Measured x

def SameReply (x : Input) :=
  x.offer.act.time.earlier x.reply.time = true ∧ x.reply.what.delivery = x.offer.act.uid ∧ x.reply.uid ≠ x.offer.act.uid ∧
    x.reply.uid ≠ x.sample.uid ∧ ∀ p ∈ x.paid, p.uid ≠ x.reply.uid

def Refused (x : Input) :=
  x.reply.what.refused = true ∧ SameReply x ∧ x.offer.received = false ∧
    DefaultTime.Current x.debt x.cut (block x)

def DelayByRefusal (x : Input) :=
  Proper x ∧ Refused x ∧ x.ready = true ∧ DefaultTime.Open (scene x)

theorem history_iff (x) : history x = true ↔ History x := by
  cases h : x.debt.object <;>
    simp [history, History, h, goods, Trace.ordered_iff, List.all_eq_true, direct_iff, and_assoc]

theorem whole_iff (x) :
    (run x).inspection.conforms = true ↔ Whole x := by
  change (Quality.inspect .alternative (terms x) x.offer).conforms = true ↔ _
  rw [Quality.conformity_iff]
  simp [Whole, Quality.Exact, terms, Qualifies, Owes, Recipient.towards, recipients, file,
    rest, DefaultTime.remaining, scene, ← received_iff, Moment.through_iff, and_assoc]

theorem quality_iff (x) : (run x).quality = .yes ↔ Measured x :=
  quality_yes_iff _ _ _ _ _ _

theorem recipient_iff (x) :
    (run x).authorized = true ↔ Authorized x.debt x.mandates x.offer.act :=
  authorized_iff (rest x) x.mandates x.offer.act

theorem assess_iff (ok r q) :
    assess ok r q = .yes ↔ ok = true ∧ r.conforms = true ∧ q = .yes := by
  unfold assess
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
    cases he : r.place <;> simp_all [Quality.Report.conforms] <;> split <;> simp
  · next h =>
    simp only [Bool.and_eq_true, and_assoc] at h
    simp [Quality.Report.conforms, and_assoc]
    exact fun a b c d _ _ => h ⟨a,b,c,d⟩

theorem proper_iff (x) : (run x).proper = .yes ↔ Proper x := by
  change assess (history x && (run x).authorized) (run x).inspection (run x).quality = .yes ↔ _
  rw [assess_iff, Bool.and_eq_true, history_iff, recipient_iff, whole_iff, quality_iff, and_assoc]
  rfl

theorem answer_iff (x) : answerFor x = true ↔ SameReply x := by
  simp [answerFor, SameReply, List.all_eq_true, and_assoc]

theorem refusal_iff (x) : (run x).refused = true ↔ Refused x := by
  change refusal x = true ↔ _
  simp [refusal, Refused, answer_iff, DefaultTime.active_iff, and_assoc]

theorem ground_iff (x) :
    ground x = true ↔ Refused x ∧ x.ready = true ∧ DefaultTime.Open (scene x) := by
  change ((run x).refused && x.ready && DefaultTime.openDebt (scene x)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, refusal_iff, DefaultTime.open_iff, and_assoc]

theorem late_iff (x) : (run x).late = .yes ↔ DelayByRefusal x := by
  change (if ground x then (run x).proper else Evidence.no) = .yes ↔ _
  rw [DelayByRefusal, ← proper_iff, ← ground_iff]
  cases ground x <;> simp

theorem balance_iff (x : Input) (k : Nat) :
    (run x).remaining = k ↔
      ∃ n, Received x.debt x.offer.act.time x.paid n ∧ x.debt.units - n = k := by
  simp [run, rest, DefaultTime.remaining, scene, ← received_iff]

theorem rejected_amount {x : Input} (h : (run x).late = .yes) :
    x.offer.received = false ∧ (run x).remaining = x.offer.act.what.units ∧
      0 < (run x).remaining := by
  obtain ⟨⟨_,_,full,_⟩,⟨_,_,unpaid,_⟩,_⟩ := (late_iff x).mp h
  obtain ⟨_,_,_,_,_,pos,⟨n,paid,same⟩,_⟩ := full
  have left := (balance_iff x _).mpr ⟨n,paid,same.symm⟩
  exact ⟨unpaid,left,left.symm ▸ pos⟩

end Dogma.OfferScale
