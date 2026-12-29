import Dogma.ConveyanceRegime

set_option autoImplicit false
namespace Dogma.Cession.Regime

open Exchange



def finalPayment (x : File) (h : Facts) : Option Moment := do
  let p ← bill x h.cut h.prices
  if p.left = 0 then return (← h.prices.getLast?).time
  else none

theorem payment_iff {x h} (ok : Proper x h) (t) :
    finalPayment x h = some t ↔
      ∃ z e, term x = some z ∧ h.prices.getLast? = some e ∧ e.time = t ∧
        Received z.bond h.cut h.prices z.bond.units := by
  have eqv (z : Term) (w : term x = some z) :
      (statement z h.cut h.prices).left = 0 ↔
        Received z.bond h.cut h.prices z.bond.units := by
    obtain ⟨n,k,le⟩ := ok.2.2.2.2.1 z w
    rw [← received_iff] at k ⊢
    simp only [statement]
    omega
  cases w : term x with
  | none => simp [finalPayment,bill,w]
  | some z =>
    simp only [finalPayment,bill,w,Option.map,bind,Option.bind,Option.some.injEq,
      exists_eq_left,eqv z w]
    cases h.prices.getLast? <;> simp [eqv z w,and_comm]

def rule (x : File) (h : Facts) : Bargains.Rule :=
  match h.pact with
  | none | some .immediate => .atAgreement
  | some (.notBefore t) => .delayed t.day
  | some (.act v _) => .byAct v
  | some .fullPrice => .atPrice ((finalPayment x h).map Moment.day)

def statute (h : Facts) : Option Bargains.Rule :=
  h.law.map fun t => .delayed t.day


def later (a b : Moment) := if a.through b then b else a

def position (x : File) (h : Facts) : Nat :=
  let a := x.m.date
  match h.law with
  | some t => (later a t).pos
  | none => match h.pact with
    | none | some .immediate => a.pos
    | some (.notBefore t) => (later a t).pos
    | some (.act _ p) => p
    | some .fullPrice => ((finalPayment x h).getD a).pos

def date (x : File) (h : Facts) : Option Moment := do
  let d ← Bargains.day h.voices (rule x h) (statute h)
  let t : Moment := ⟨d,position x h⟩
  if x.m.date.through t then some t else none

def Scheduled (x : File) (h : Facts) (t : Moment) :=
  Bargains.Trigger x.m.date.day t.day ((statute h).getD (rule x h)) ∧
    t.pos = position x h ∧ x.m.date.through t = true

theorem date_iff {x h} (a : Proper x h) (t) :
    date x h = some t ↔ Scheduled x h t := by
  have w := ((proper_iff ..).mp a).2.2.2.1
  have days (d : Nat) : Bargains.day h.voices (rule x h) (statute h) = some d ↔
      Bargains.Trigger x.m.date.day d ((statute h).getD (rule x h)) := by
    simp only [Bargains.day,w,Option.bind,Bargains.release_iff]
  cases t with
  | mk d p =>
    simp only [date,bind,Option.bind_eq_some,days,Scheduled]
    constructor
    · rintro ⟨k,v,c⟩
      split at c
      · cases c; exact ⟨v,rfl,by assumption⟩
      · contradiction
    · rintro ⟨v,rfl,z⟩
      exact ⟨d,v,if_pos z⟩

theorem ordinary {x h} (a : Proper x h) (p : h.pact = none) (s : h.law = none) :
    date x h = some x.m.date := by
  rw [date_iff a]
  simp [Scheduled,position,statute,rule,p,s,Bargains.Trigger,Moment.through_iff]

theorem mandatory {x h t} (a : Proper x h) (s : h.law = some t) :
    date x h = some (later x.m.date t) := by
  rw [date_iff a]
  simp only [Scheduled,position,statute,s,Option.map,Option.getD,Bargains.Trigger,later]
  split <;> simp [Moment.through_iff] at * <;> omega


def moved (x : File) (t : Moment) : File := {x with m := {x.m with date := t}}

theorem unchanged (x t cut ps) :
    term (moved x t) = term x ∧ bill (moved x t) cut ps = bill x cut ps := by
  have a : term (moved x t) = term x := by
    cases e : x.offer <;> simp [term,moved,e,obligation]
  exact ⟨a,by simp [bill,a]⟩

theorem laterFormed {x h} (a : Proper x h) {t} (b : t.through h.cut = true) :
    Formed (moved x t) h.cut :=
  ⟨b,a.2.2.1.2⟩

inductive Stage where
  | waiting
  | scheduled (date : Moment)
  | checkConsent (date : Moment)
  | assessed (date : Moment) (title : Title)
  deriving DecidableEq, Repr

def inspectDate (x : File) (h : Facts) (t : Moment) : Stage :=
  let y := moved x t
  if !t.through h.cut then .scheduled t
  else if !Votes.features y.right y.m y.right.b.units h.approvals then .checkConsent t
  else .assessed t (effects y h.review h.reading h.cut h.seen h.prices h.costs)

def stage (x : File) (h : Facts) :=
  match date x h with
  | none => Stage.waiting
  | some t => inspectDate x h t

def Reached (x : File) (h : Facts) (t : Moment) :=
  Scheduled x h t ∧ t.through h.cut = true ∧
  Votes.Permitted x.right (moved x t).m x.right.b.units h.approvals

theorem assessed_iff {x h} (a : Proper x h) (t z) :
    stage x h = .assessed t z ↔ Reached x h t ∧
      effects (moved x t) h.review h.reading h.cut h.seen h.prices h.costs = z := by
  simp only [Reached,← date_iff a,← Votes.features_iff]
  cases k : date x h with
  | none => simp [stage,k]
  | some u =>
    by_cases same : u = t
    · subst u
      cases f : t.through h.cut <;>
        cases b : Votes.features x.right (moved x t).m x.right.b.units h.approvals <;>
        simp [stage,k,inspectDate,moved,f] at b ⊢ <;> simp [b]
    · simp only [stage,k,inspectDate]
      split <;> simp [same]
      split <;> simp [same]

theorem waiting_iff {x h} (a : Proper x h) :
    stage x h = .waiting ↔ ¬ ∃ t, Scheduled x h t := by
  simp only [← date_iff a]
  cases e : date x h with
  | none => simp [stage,e]
  | some t =>
    simp only [stage,e,inspectDate]
    split <;> simp
    split <;> simp

inductive Source where
  | statutory | express | silence
  deriving Repr, DecidableEq

def source (h : Facts) : Source :=
  if h.law.isSome then .statutory else if h.pact.isSome then .express else .silence

theorem silence_iff (h : Facts) :
    source h = .silence ↔ h.law = none ∧ h.pact = none := by
  cases a : h.law <;> cases b : h.pact <;> simp [source,a,b]

structure Decision where
  agreement : File
  timing : Source
  account : Option Price
  progress : Stage
  deriving Repr, DecidableEq

def evaluate (p : Papers) (h : Facts) : Except Stop Decision :=
  match prepare p h with
  | .error r => .error r
  | .ok x => .ok ⟨x,source h,bill x h.cut h.prices,stage x h⟩

theorem evaluate_iff (p h d) :
    evaluate p h = .ok d ↔
      p = .ofFile d.agreement ∧ Proper d.agreement h ∧
      d.timing = source h ∧ d.account = bill d.agreement h.cut h.prices ∧
      d.progress = stage d.agreement h := by
  rw [← and_assoc,← prepare_iff]
  cases d
  cases a : prepare p h <;> simp [evaluate,a]
  rintro rfl
  simp [eq_comm]

theorem stopped_iff (p h r) :
    evaluate p h = .error r ↔ prepare p h = .error r := by
  cases a : prepare p h <;> simp [evaluate,a]



inductive Layer where
  | contract | sale | gift | transfer382 | cession388
  deriving Repr, DecidableEq

def layers (d : Decision) : List Layer :=
  [.contract, if d.agreement.offer == .gift then .gift else .sale, .transfer382, .cession388]

theorem layers_iff {p h d} (a : evaluate p h = .ok d) (l) :
    l ∈ layers d ↔ l = .contract ∨ l = .transfer382 ∨ l = .cession388 ∨
      (l = .gift ∧ p.offer = some .gift) ∨
      (l = .sale ∧ ∃ k n t, p.offer = some (.sale k n t)) := by
  obtain ⟨rfl,ok,_⟩ := (evaluate_iff ..).mp a
  have w := ((proper_iff ..).mp ok).1
  cases e : d.agreement.offer <;> cases l <;>
    simp [cash,e,layers,Papers.ofFile,and_assoc] at w ⊢

theorem missingPrice_iff (p h) :
    evaluate p h = .error .unpriced ↔ p.offer = none := by
  rw [stopped_iff]
  cases e : p.offer <;> simp only [prepare,e]
  repeat' first | split | simp

theorem giftBan_iff (p h) :
    evaluate p h = .error .giftBan ↔
      p.offer = some .gift ∧ h.voidBasis = false ∧ h.giftBan = true := by
  rw [stopped_iff]
  cases e : p.offer with
  | none => simp [prepare,e]
  | some i =>
    cases i <;> cases b : h.voidBasis <;> cases g : h.giftBan <;>
      simp [prepare,e,cash,Papers.file,b,g] <;> repeat' first | split | simp

theorem scheduled_iff {p h d} (a : evaluate p h = .ok d) (t) :
    d.progress = .scheduled t ↔ Scheduled d.agreement h t ∧ t.through h.cut = false := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,← date_iff ok]
  cases e : date d.agreement h with
  | none => simp [stage,e]
  | some u =>
    by_cases k : u = t
    · subst u
      cases w : t.through h.cut <;> simp [stage,e,inspectDate,w]
      split <;> simp
    · simp only [stage,e,inspectDate]
      split <;> simp [k]
      split <;> simp [k]

theorem consent_iff {p h d} (a : evaluate p h = .ok d) (t) :
    d.progress = .checkConsent t ↔ Scheduled d.agreement h t ∧ t.through h.cut = true ∧
      ¬Votes.Permitted d.agreement.right (moved d.agreement t).m
        d.agreement.right.b.units h.approvals := by
  obtain ⟨_,ok,_,_,b⟩ := (evaluate_iff ..).mp a
  rw [b,← date_iff ok,← Votes.features_iff]
  cases e : date d.agreement h with
  | none => simp [stage,e]
  | some u =>
    by_cases k : u = t
    · subst u
      cases w : t.through h.cut <;> simp [stage,e,inspectDate,w,moved]
    · simp only [stage,e,inspectDate]
      split <;> simp [k]
      split <;> simp [k]

theorem voidBasis_iff (p h) :
    evaluate p h = .error .voidBasis ↔
      h.voidBasis = true ∧ (p.offer = some .gift ∨ ∃ k n u, p.offer = some (.sale k n u)) := by
  rw [stopped_iff]
  cases e : p.offer with
  | none => simp [prepare,e]
  | some i =>
    cases i <;> cases v : h.voidBasis <;>
      simp [prepare,e,cash,Papers.file,v,and_assoc] <;> repeat' first | split | simp

end Dogma.Cession.Regime
