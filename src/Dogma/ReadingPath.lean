import Dogma.CommonRight
import Dogma.Domain




set_option autoImplicit false
namespace Dogma.Repeat.Pathway
open Life Life.Ledger Mixed Revision Integrated Common

inductive Action where
  | choose (path : Repeat.Route)
  | submit
  | pay (path : Repeat.Route)
  | restore
  deriving Repr, DecidableEq

structure Step where
  id : Nat
  debt : Nat
  source : Nat
  atTime : Moment
  byWhom : Nat
  toWhom : Nat
  kind : Action
  sum : Nat
  deriving Repr, DecidableEq

structure Opening where
  history : Common.History
  prior : List Nat
  deriving Repr, DecidableEq



def emptyStart (i : Integrated.Request) (z : Integrated.Report) (h : Common.History) : Bool :=
  i.payouts.isEmpty && i.documents.isEmpty && i.base.offers.isEmpty &&
  h.recorded.isNone && h.file.receipts.isEmpty && h.actual.paid == 0 &&
  h.returned == 0 && h.e.act != Evidence.conflict &&
  (i.input.story.raw.events.all fun a => a == h.e.second || before a h.e.second) &&
  z.history == i.input.story.raw.events

def inside : Fact → List EventId
  | .noticeSent i _ | .noticeReceived i | .releaseDeclined i _
  | .demandReceived i | .replyDeadline i _ | .replySent i _
  | .replyReceived i | .remedies i _ _ _ => [i]
  | .coverageConsent i j _ | .coverageDeadline i j _ => [i,j]
  | .opened | .agreed .. | .creditorConsent | .security .. | .demand .. | .paid ..
  | .offsetApplied .. => []

def mentioned : List Event → List EventId
  | [] => []
  | x::xs => inside x.fact ++ mentioned xs

def linked : Option Model.Link → List EventId
  | none => []
  | some x => x.call::x.policy::x.primary.toList



def reserved (i : Integrated.Request) (z : Integrated.Report) :=
  let ms := i.input.story.rules.reimbursements
  (z.history.map Event.id) ++ ((ms.map Model.Recourse.payment) ++ ((ms.map Model.Recourse.source) ++
    (linked i.input.story.rules.link ++ mentioned z.history)))

def start (i : Integrated.Request) (s : Supplement) : Option Opening := do
  let z ← (Integrated.evaluate i strict).toOption
  let e ← (extract z s).toOption
  let h := collect z s e
  if emptyStart i z h then some ⟨h,reserved i z⟩ else none

theorem start_iff (i : Integrated.Request) (s : Supplement) (b : Opening) :
    start i s = some b ↔ ∃ z e, Integrated.Recorded i z ∧ z.passes strict=true ∧
    extract z s=.ok e ∧ emptyStart i z (collect z s e)=true ∧
    b=⟨collect z s e,reserved i z⟩ := by
  constructor
  · intro h
    unfold start at h
    cases r : Integrated.evaluate i strict with
    | error => simp [r,Except.toOption] at h
    | ok z =>
      cases t : extract z s with
      | error => simp [r,Except.toOption,t] at h
      | ok e =>
        simp [r,Except.toOption,t] at h
        exact ⟨z,e,(Integrated.graph.mp r).1,(Integrated.graph.mp r).2,t,h.1,h.2.symm⟩
  · rintro ⟨z,e,o,k,x,t,rfl⟩
    have g := Integrated.graph.mpr (show Integrated.Recorded i z ∧ z.passes strict=true from ⟨o,k⟩)
    simp [start,g,Except.toOption,x,t]

def path : Repeat.Route → Life.Ledger.Path
  | .creditor => .refund
  | .debtor => .repeatRegress

def liable (b : Opening) : Repeat.Route → Nat
  | .creditor => b.history.file.creditor
  | .debtor => b.history.e.claim.debtor

def persons (b : Opening) : Action → Nat × Nat
  | .choose r => (b.history.e.claim.holder,liable b r)
  | .submit => (b.history.e.claim.holder,b.history.e.claim.debtor)
  | .pay r => (liable b r,b.history.e.claim.holder)
  | .restore => (b.history.file.creditor,b.history.e.claim.debtor)

structure Book where
  last : Moment
  used : List Nat
  h : Common.History
  deriving Repr, DecidableEq

def initial (b : Opening) : Book :=
  ⟨⟨b.history.e.second.day,b.history.e.second.order⟩,b.prior,b.history⟩



def named (b : Opening) (t : Moment) (x : Book) (r : Step) : Bool :=
  decide (r.id ∉ x.used) && x.last.earlier r.atTime && r.atTime.through t &&
  r.debt == b.history.e.second.debt && r.source == b.history.e.claim.source &&
  (r.byWhom,r.toWhom) == persons b r.kind &&
  match r.kind with
  | .choose _ => r.sum == 0
  | _ => decide (0 < r.sum)

def Identified (b : Opening) (t : Moment) (x : Book) (r : Step) : Prop :=
  r.id ∉ x.used ∧ x.last.earlier r.atTime=true ∧ r.atTime.through t=true ∧
  r.debt=b.history.e.second.debt ∧ r.source=b.history.e.claim.source ∧
  (r.byWhom,r.toWhom)=persons b r.kind ∧
  match r.kind with
  | .choose _ => r.sum=0
  | _ => 0<r.sum

theorem named_iff (b : Opening) (t : Moment) (x : Book) (r : Step) :
    named b t x r=true ↔ Identified b t x r := by
  cases k : r.kind <;> simp [named,Identified,k,and_assoc]

def paper (h : Common.History) (r : Step) : FilingReview.Row :=
  ⟨⟨r.source,r.atTime.day,r.atTime.pos,r.byWhom,r.toWhom,r.sum⟩,
   .eligible h.e.second h.e.claim,h.file.receipts,none⟩

def receipt (h : Common.History) (r : Step) (a : Repeat.Route) : FilingReview.Receipt :=
  ⟨⟨r.id,r.debt,r.atTime.day,r.atTime.pos,.paid r.byWhom r.toWhom h.e.claim.debtor r.sum⟩,
    ⟨r.id,r.source,path a⟩,r.sum⟩

def agrees (h : Common.History) (q : Plan) (a : Repeat.Route) :=
  (h.pick q.election).all (· == path a)

def authorized (h : Common.History) (q : Plan) (p : Rights) (r : Step) : Bool :=
  match r.kind with
  | .choose a | .pay a => p.enables a && agrees h q a
  | .submit => p.regress && agrees h q .debtor && h.e.act != Evidence.no &&
    (paper h r).valid .checkBalance
  | .restore =>
    match assess h q p with
    | .due _ _ _ available => decide (r.sum ≤ available)
    | _ => false

def update (h : Common.History) (r : Step) : Common.History :=
  match r.kind with
  | .choose a => {h with recorded:=some (path a)}
  | .submit =>
    {h with e:={h.e with act:=.yes}, file:={h.file with documents:=h.file.documents ++ [paper h r]}}
  | .pay a =>
    let row := receipt h r a
    {h with
      recorded:=some (path a)
      file:={h.file with receipts:=h.file.receipts ++ [row]}
      actual:={h.actual with paid:=h.actual.paid+r.sum, payments:=h.actual.payments ++ [row.mark]}}
  | .restore => {h with returned:=h.returned+r.sum}

def next (x : Book) (r : Step) : Book := ⟨r.atTime,r.id::x.used,update x.h r⟩




def capped (h : Common.History) : Bool :=
  decide (h.actual.paid ≤ h.e.claim.limit) &&
  decide (h.cash.fromCreditor + h.returned ≤ h.e.claim.limit)

inductive Refusal where | notLinked | noGround | excess | incompatible
  deriving Repr, DecidableEq

def move (b : Opening) (t : Moment) (q : Plan) (p : Rights) (x : Book) (r : Step) :
    Except Refusal Book :=
  if !named b t x r then .error .notLinked
  else if !authorized x.h q p r then .error .noGround
  else if !capped (next x r).h then .error .excess
  else if assess (next x r).h q p = .incompatible then .error .incompatible
  else .ok (next x r)

end Dogma.Repeat.Pathway
