import EqCRead

set_option autoImplicit false
namespace Compare.C
open Life Life.Model
open Obligations.Surety (Moment Reply DemandFacts)
open Obligations.DebtAssumption
open Obligations.PerformanceTerm (Window)
abbrev FileN := File Nat Nat Nat
abbrev Sec := SecurityFile Nat Nat
abbrev Row := Obligations.ClaimTransfer.Entry Nat (Posting Nat Nat Nat)


structure Slice where
  h : History
  rules : Rules
  closing : Bool
  cut : Moment

def today (i : Input) : Slice :=
  let h := Timeline.project i.raw
  ⟨h,i.rules,true,endDay h⟩

def untilCall (i : Input) (q : Event) : Slice :=
  let h := Timeline.project i.raw
  ⟨⟨h.terms,q.day,h.events.takeWhile (fun e => e.id != q.id)⟩,i.rules,false,pre q⟩

theorem slice_eq {i : Input} {a : Answer} (d : Derivation i a) :
    (today i).h = a.h ∧ (today i).rules = a.rules ∧
    (∀ q, (untilCall i q).h = prior a.h q) := by
  have eq := ((Timeline.prepare_iff _ _).mp d.prepared).2.2
  exact ⟨eq,d.reading.symm,fun _ => by simp [untilCall,eq,prior]⟩

def makePolicy (t : Life.Terms) (e : Event) (who : Nat) : Option Policy :=
  match e.fact with
  | .security w l sub =>
    if w == t.original then some ⟨t.debt,e.id,who,t.creditor,t.surety,e.day,l,sub⟩ else none
  | _ => none

theorem policy_enc (t : Life.Terms) (e : Event) (who l : Nat) (sub : Bool)
    (he : e.fact = .security t.original l sub) :
    makePolicy t e who = some ⟨t.debt,e.id,who,t.creditor,t.surety,e.day,l,sub⟩ := by
  simp [makePolicy,he]

def row (t : Life.Terms) (policy : Nat) (e : Event) : Option Row :=
  match e.fact with
  | .paid payer payee who n =>
    if payee != t.creditor then none
    else
      let capacity := if payer == t.surety then Capacity.priorSurety policy who
                      else if payer == who then .principal else .third who
      some ⟨e.debt,e.id,stamp e,.external ⟨payer,payee,0,n,capacity⟩⟩
  | .offsetApplied who n =>

    some ⟨e.debt,e.id,stamp e,.external ⟨who,t.creditor,0,n,.carried⟩⟩
  | _ => none

theorem prior_row (t : Life.Terms) (policy : Nat) (e : Event) (who n : Nat)
    (he : e.fact = .paid t.surety t.creditor who n) :
    row t policy e = some ⟨e.debt,e.id,stamp e,
      .external ⟨t.surety,t.creditor,0,n,.priorSurety policy who⟩⟩ := by
  simp [row,he]

theorem offset_row (t : Life.Terms) (policy : Nat) (e : Event) (who n : Nat)
    (he : e.fact = .offsetApplied who n) :
    row t policy e = some ⟨e.debt,e.id,stamp e,.external ⟨who,t.creditor,0,n,.carried⟩⟩ := by
  simp [row,he]

def relation (t : Life.Terms) (opening : Event) (a : Option Event) : Ref Nat Nat :=
  ⟨opening.id,t.debt,(a.map Event.id).getD 0,0,t.creditor,t.original,t.incoming⟩

def agreement (t : Life.Terms) (opening : Event) (a : Option Event) : Option (Agreement Nat Nat) :=
  let r := relation t opening a
  let terms := fun cl => Agreement.mk r .creditorAndIncoming ⟨t.business,t.business,t.business⟩ cl none
  match a.map Event.fact with
  | none => some (terms .ordinary)
  | some (.agreed .creditorAndIncoming false true) => some (terms .release)
  | some (.agreed .creditorAndIncoming false false) => some (terms .ordinary)
  | some (.agreed .creditorAndIncoming true false) => some (terms .subsidiary)
  | _ => none

def messages (r : Ref Nat Nat) (e : Event) : Option (Message Nat Nat) :=
  match e.fact with
  | .releaseDeclined a true =>
      if r.agreement == a then
        some ⟨r,.declineRelease,r.original,r.creditor,stamp e,.received (stamp e),stamp e⟩
      else none
  | _ => none

def allow (r : Ref Nat Nat) (policy provider : Nat) (e : Event) :
    Option (Permission Nat Nat) :=
  match e.fact with
  | .coverageConsent s a who =>
    if a == r.agreement && s == policy then
      some ⟨policy,r,provider,r.creditor,some [who],stamp e,stamp e,false⟩ else none
  | _ => none

theorem only_named (r : Ref Nat Nat) (policy provider : Nat) (e : Event) (w : Nat)
    (he : e.fact = .coverageConsent policy r.agreement w) :
    allow r policy provider e =
      some ⟨policy,r,provider,r.creditor,some [w],stamp e,stamp e,false⟩ ∧
    ((allow r policy provider e).any (fun x => x.debtors.any (·.contains r.incoming)) = true ↔
      w = r.incoming) := by
  simp [allow,he,Option.any,List.contains,List.elem]
  cases eq : r.incoming == w <;> simp at eq ⊢ <;> first | exact eq.symm | exact Ne.symm eq

def window (v : Surety.Frame) : Option Window := do
  let first ← v.noticeSent
  let last ← v.consentBy
  if h : first.day ≤ last.last then some ⟨first.day,last.last,h⟩ else none

def schedule (since : Option Nat) : Obligations.ClaimTransfer.ExerciseTerms :=
  match since with
  | some b => {maturity := .fixed ⟨b-1,b-1,Nat.le_refl _⟩}
  | none => {maturity := .afterEvent ⟨none,none⟩ .immediate}

def source (u : Slice) (o : Event) (since : Option Nat) : Source Nat Nat Nat :=
  let t := u.h.terms
  { contract := o.id, claim := ⟨t.debt,t.original,t.creditor,0,t.principal,true,.ordinary⟩,
    exercise := schedule since, time := stamp o, through := u.cut }

theorem opening_source (u : Slice) (o : Event) (b : Option Nat) :
    (source u o b).claim.quantity = u.h.terms.principal ∧
    (source u o b).claim.id = u.h.terms.debt ∧
    (source u o b).time = stamp o ∧ (source u o b).through = u.cut := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def buildFile (u : Slice) (o : Event) (v : Surety.Frame) (k : Policy)
    (a : Agreement Nat Nat) (since : Option Nat) : FileN :=
  { debt := source u o since, agreement := a,
    facts := { completeThrough := u.cut, assents := v.agreement.elim [] (fun x => a.simultaneous (stamp x)), messages := u.h.events.filterMap (messages a.ref) },
    journal := u.h.events.filterMap (row u.h.terms k.id) }


def buildSec (u : Slice) (v : Surety.Frame) (e : Event) (r : Ref Nat Nat)
    (late : LateRefusal := .noInterruption) : Sec :=
  { ref := r, id := e.id, provider := u.h.terms.surety, asset := none,
    instrument := {securedId := r.debt,method := .surety,effective := true},
    validFrom := stamp e, permissions := u.h.events.filterMap (allow r e.id u.h.terms.surety),
    suretyNotice := window v, lateRefusal := late }

def member (t : Life.Terms) (w : Nat) (c : Cover Nat) : Bool :=
  (w == t.original && (c.status == .original || c.status == .both)) ||
  (w == t.incoming && (c.status == .incoming || c.status == .both))

def receipts (k : Policy) (xs : List (ThirdSuretyPayment Nat Nat)) : Journal :=
  xs.filterMap fun y =>
    if y.payer == k.surety && y.receipt.under == some k.id then some y.receipt else none

def outside (t : Life.Terms) (e : Event) : Bool :=
  match e.fact with
  | .paid _ w _ _ => w == t.creditor
  | .offsetApplied .. => true
  | _ => false



def directPart (u : Slice) (v : Surety.Frame) (who : Nat) : Option Nat := do
  let d ← v.demand
  if d.person != who then none else
  let m ← v.ways.head?
  if (u.h.events.any fun e => outside u.h.terms e && before m.evidence e) ||
     (v.agreement.any (before m.evidence)) || m.specialBar ||
     (m.offset != 0 && m.debit != 0) then none
  else some (m.offset + m.debit)

def demandData (u : Slice) (v : Surety.Frame) (k : Policy) : Option DemandFacts := do
  if !k.sub then return {}
  let reply ← oldStage u.h.asOf u.closing u.rules.reading v k.who
  if !k.route.ready ⟨reply,0,false⟩ then return ⟨reply,0,false⟩
  let n ← directPart u v k.who
  return ⟨reply,n,false⟩

inductive Gap where
  | incomplete | outsideFrame | noContract | noCall | noLink | badLink | outsideRules
  | problem (why : Problem)
  deriving DecidableEq

structure Old where
  u : Slice
  v : Surety.Frame
  k : Policy
  f : FileN
  security : Sec
  status : Cover Nat
  mode : Mode
  rest : Nat
  journal : Journal
  breach : Option Bool
  demand : Option DemandFacts

def runSlice (u : Slice) (who : Nat) (late : LateRefusal := .noInterruption) : Except Gap Old := do
  let t := u.h.terms
  let v := readFrame u.h
  if who != t.original && who != t.incoming then throw .outsideFrame
  let some o := v.opening | throw .outsideFrame
  let some e := v.policy | throw .noContract
  let some k := makePolicy t e who | throw .outsideFrame
  let some a := agreement t o v.agreement | throw .outsideRules
  if v.payments.any (fun x => outside t x) && u.rules.funds != .ownExpense then throw .outsideRules
  if !v.offsets.isEmpty && u.rules.offsetBy == .unverified then throw .outsideRules
  let since := if who == t.original then u.rules.breachD else u.rules.breachN
  let f := buildFile u o v k a since
  let c := buildSec u v e a.ref late
  let (s,d) ← (f.atTime u.cut u.cut).mapError Gap.problem
  let status ← (f.securityAt c u.cut u.cut).mapError Gap.problem
  let breach := if s.account.remaining == 0 ||
      (if who == t.original then !d.mode.owesOriginal else !d.mode.owesIncoming) then some false
    else if who == t.original && d.mode == .subsidiary then none
    else since.map (fun b => decide (b ≤ u.cut.day))
  return ⟨u,v,k,f,c,status,d.mode,s.account.remaining,receipts k s.thirdSuretyPayments,
    breach,demandData u v k⟩

def runOld (i : Input) (who : Nat) : Except Gap Old :=
  if i.through.any (fun d => decide (i.raw.asOf ≤ d)) then runSlice (today i) who
  else .error .incomplete

def locate (i : Input) : Except Gap (Surety.Request × Link × Slice) := do
  if !(i.through.any (fun d => decide (i.raw.asOf ≤ d))) then throw .incomplete
  let some q := (readFrame (today i).h).callSent | throw .noCall
  let some l := i.rules.link | throw .noLink
  if l.call != q.sent.id then throw .badLink
  let u := untilCall i q.sent
  let v := readFrame u.h
  let some e := v.policy | throw .badLink
  if e.id != l.policy || l.primary.any (fun r => !(v.demand.any fun d =>
      d.sent.id == r && d.person == l.forWhom)) then throw .badLink
  return (q,l,u)

def finishCall (l : Link) (u : Slice) : Except Gap Old := do
  let old ← runSlice u l.forWhom
  if old.k.sub && l.primary.isNone then throw .badLink
  return old

def historical (i : Input) : Except Gap (Surety.Request × Old) := do
  let (q,l,u) ← locate i
  (finishCall l u).map (fun a => (q,a))

def Old.spent (a : Old) := a.k.used a.u.cut.day a.journal
def Old.bound (a : Old) :=
  if member a.u.h.terms a.k.who a.status then min a.status.principal (a.k.limit-a.spent) else 0

def Old.amount (a : Old) : Option (Except Obligations.Surety.Issue Nat) := do
  let d ← a.demand
  let br ← a.breach
  let principal := if br && member a.u.h.terms a.k.who a.status then a.rest else 0
  return a.k.amount a.u.cut.day a.journal principal d

def Old.claim (a : Old) : Option (Except Obligations.Surety.Issue (Option (Obligations.Obligation Nat Nat))) := do
  let d ← a.demand
  let br ← a.breach
  let principal := if br && member a.u.h.terms a.k.who a.status then a.rest else 0
  return a.k.claim a.u.cut.day a.journal principal d


def Old.third (a : Old) : Option (Except Problem (Option (Obligations.Obligation Nat Nat))) := do
  let subject := if a.status.status == .incoming then a.u.h.terms.incoming else a.u.h.terms.original
  if subject != a.k.who || a.breach.isNone || a.mode == .subsidiary && subject == a.u.h.terms.original
     then none else
  let b ← if subject == a.u.h.terms.original then a.u.rules.breachD else a.u.rules.breachN
  if b == 0 then none else
  let d ← a.demand
  let t := {a.k.terms with debtor := a.u.h.terms.original}
  return a.f.thirdSurety a.security t 0 a.u.cut a.u.cut d


def Old.beforeDemand (a : Old) : Option (Except Gap Nat) := do
  let d ← a.v.demand
  if d.person != a.k.who then none else
  let front := {a.u.h with asOf := d.sent.day, events := a.u.h.events.takeWhile (fun e => e.id != d.sent.id)}
  let u : Slice := ⟨front,a.u.rules,false,pre d.sent⟩
  return (runSlice u d.person).map Old.rest

end Compare.C
