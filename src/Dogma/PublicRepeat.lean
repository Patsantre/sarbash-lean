import IntegratedSafety
import IntegratedReview
import Dogma.Recovery



set_option autoImplicit false
namespace Dogma.Repeat
open Life Life.Ledger Mixed Revision

structure Duty where
  paid : Event
  debtor : Person
  surety : Person
  deriving Repr, DecidableEq




def discharge (z : Integrated.Report) (i : EventId) : Option Duty := do
  let a := z.answer.principal
  let t := a.book.terms
  let c ← a.security.contract
  let l ← a.book.lookup i
  let .paid d k w _ := l.event.fact | none
  if before c.issued l.event && d == w && k == t.creditor && l.credited > 0 &&
      l.remaining == 0 then some ⟨l.event,d,t.surety⟩ else none


def PaidSelf (z : Integrated.Report) (i : EventId) (x : Duty) : Prop :=
  let a := z.answer.principal
  ∃ c l d n, a.security.contract = some c ∧ a.book.lookup i = some l ∧
    l.event.fact = .paid d a.book.terms.creditor d n ∧
    before c.issued l.event = true ∧ 0 < l.credited ∧ l.remaining = 0 ∧
    x = ⟨l.event,d,a.book.terms.surety⟩

theorem discharge_iff (z : Integrated.Report) (i : EventId) (x : Duty) :
    discharge z i = some x ↔ PaidSelf z i x := by
  unfold discharge PaidSelf
  dsimp only
  cases hc : z.answer.principal.security.contract with
  | none => simp [hc]
  | some c =>
    cases hl : z.answer.principal.book.lookup i with
    | none => simp [hc,hl]
    | some l =>
      simp only [Option.bind_eq_bind, Option.bind,Option.some.injEq,exists_eq_left]
      cases h : l.event.fact <;> simp [h,hc,hl,eq_comm (b := x), and_assoc]
      simp only [and_assoc,and_left_comm,and_comm,eq_comm]




def sliceBefore (z : Integrated.Report) (d : Duty) :=
  Life.Model.prior z.answer.principal.h d.paid

def supportBefore (z : Integrated.Report) (d : Duty) : Option Surety.Position := do
  let h := sliceBefore z d
  let p := z.answer.principal.rules
  let b ← (Ledger.evaluate h (Life.Model.ledger h p)).toOption
  let v ← (Surety.evaluate h (Life.Model.facts h p b false)).toOption
  let c ← v.contract
  if z.answer.principal.security.contract≠some c then return ← none
  Life.Model.side v d.debtor

def ProtectedDischarge (z : Integrated.Report) (d : Duty) :=
  let h := sliceBefore z d
  let p := z.answer.principal.rules
  ∃ (b : Ledger.Book) (v : Surety.Report) (c : Surety.Contract) (x : Surety.Position) (n : Nat), Ledger.evaluate h (Life.Model.ledger h p)=.ok b ∧
    Surety.evaluate h (Life.Model.facts h p b false)=.ok v ∧
    v.contract=some c ∧ z.answer.principal.security.contract=some c ∧
    Life.Model.side v d.debtor=some x ∧ x.cover.value=some true ∧
    x.covered=some n ∧ 0<n

def activeBefore (z : Integrated.Report) (d : Duty) : Bool :=
  (supportBefore z d).any fun x => x.cover.value==some true && x.covered.any (fun n => 0<n)

theorem support_iff (z d x) :
    supportBefore z d=some x ↔
      ∃ b v c, Ledger.evaluate (sliceBefore z d)
        (Life.Model.ledger (sliceBefore z d) z.answer.principal.rules)=.ok b ∧
        Surety.evaluate (sliceBefore z d)
          (Life.Model.facts (sliceBefore z d) z.answer.principal.rules b false)=.ok v ∧
        v.contract=some c ∧ z.answer.principal.security.contract=some c ∧
        Life.Model.side v d.debtor=some x := by
  let h := sliceBefore z d
  let p := z.answer.principal.rules
  cases e : Ledger.evaluate h (Life.Model.ledger h p) with
  | error k => simp only [h,p] at e; simp [supportBefore,e,Except.toOption]
  | ok b =>
    cases f : Surety.evaluate h (Life.Model.facts h p b false) with
    | error k =>
      simp only [h,p] at e f
      simp [supportBefore,e,f,Except.toOption]
    | ok v =>
      simp only [h,p] at e f
      cases g : v.contract with
      | none => simp [supportBefore,e,f,Except.toOption,g]
      | some c =>
        by_cases j : z.answer.principal.security.contract=some c <;>
          simp [supportBefore,e,f,Except.toOption,g,j]

theorem active_iff (z d) : activeBefore z d=true ↔ ProtectedDischarge z d := by
  have q (x : Surety.Position) :
      (x.cover.value==some true && x.covered.any fun n => decide (0<n))=true ↔
      x.cover.value=some true ∧ ∃ n, x.covered=some n ∧ 0<n := by
    cases e : x.covered <;> simp [e,Option.any]
  have g : activeBefore z d=true ↔ ∃ x, supportBefore z d=some x ∧
      x.cover.value=some true ∧ ∃ n, x.covered=some n ∧ 0<n := by
    cases e : supportBefore z d with
    | none => simp [activeBefore,e,Option.any]
    | some x => simpa [activeBefore,e,Option.any] using q x
  rw [g]; simp only [support_iff,ProtectedDischarge]
  constructor
  · rintro ⟨x,⟨b,v,c,l,r,u,i,m⟩,w,n,y,k⟩
    exact ⟨b,v,c,x,n,l,r,u,i,m,w,y,k⟩
  rintro ⟨b,v,c,x,n,l,r,u,i,m,w,y,k⟩
  exact ⟨x,⟨b,v,c,l,r,u,i,m⟩,w,n,y,k⟩

inductive DutyReading where | issued | protectedNow
  deriving Repr, DecidableEq

def dutyUnder (q : DutyReading) (z : Integrated.Report) (i : EventId) :=
  match q with
  | .issued => discharge z i
  | .protectedNow => (discharge z i).bind (fun x => if activeBefore z x then some x else none)

def duty := dutyUnder .protectedNow
def Required (z : Integrated.Report) (i : EventId) (d : Duty) :=
  PaidSelf z i d ∧ ProtectedDischarge z d

theorem duty_iff (z : Integrated.Report) (i : EventId) (x : Duty) :
    duty z i=some x ↔ Required z i x := by
  simp only [duty,dutyUnder,Required,←discharge_iff,←active_iff]
  cases discharge z i with
  | none => simp
  | some d =>
    by_cases eq : d=x
    · subst x; cases f : activeBefore z d <;> simp [f]
    cases f : activeBefore z d <;> simp [f,eq]

structure Time where
  day : Nat
  pos : Nat
  deriving Repr, DecidableEq

def instant (e : Event) : Time := ⟨e.day,e.order⟩

def earlier (a b : Time) : Bool :=
  decide (a.day < b.day) || (a.day == b.day && decide (a.pos < b.pos))

theorem same_clock (a b : Event) :
    earlier (instant a) (instant b) = before a b := rfl




inductive Step where
  | unknown
  | absent
  | made (time : Time) (prompt : Evidence)
  deriving Repr, DecidableEq

def Step.atCut (a b : Time) : Step → Evidence × Evidence
  | .unknown => (.unknown,.unknown)
  | .absent => (.no,.no)
  | .made t prompt =>
    if !(earlier a t) || t == b then (.conflict,.conflict)
    else if earlier t b then (.yes,prompt) else (.no,.no)


def ordered (send receipt : Step) : Bool :=
  match send,receipt with
  | .made t _, .made u _ => earlier t u
  | _, _ => true

namespace Positions



def first (afterTime : Time) : Step → Time
  | .made t _ => t
  | _ => ⟨afterTime.day,afterTime.pos+1⟩

def recorded : Step → Time → Bool
  | .absent, _ => false
  | .unknown, _ => true
  | .made t _, x => t == x

def room (a b : Time) (s : Step) :=
  recorded s (first a s) && earlier a (first a s) && earlier (first a s) b

def both (a b : Time) (s r : Step) :=
  room a b s && room (first a s) b r

def limit (h : Bool) : Evidence := if h then .unknown else .no

def beyond : Step → Step
  | .absent => .unknown
  | s => s



def later (b : Time) (s : Step) : Step → Evidence
  | .made u _ => if earlier b u && !room b u (beyond s) then .yes else .unknown
  | _ => .unknown

def restrict (a b : Time) (s r : Step) (d : File) : File :=
  { d with sent:=(d.sent.meet (limit (room a b s))).meet (later b s r),
           delivered:=d.delivered.meet (limit (both a b s r)) }

end Positions

structure Supplement where
  discharge : EventId
  source : EventId
  dispatch : Step := .unknown
  delivery : Step := .unknown
  avertible : Evidence := .unknown

  noDemand : Bool := false
  deriving Repr, DecidableEq


def submitted (denied : Bool) (v : FilingReview.Report) : Evidence :=
  (Evidence.ofOption v.filed).meet (if denied then .no else .unknown)

theorem no_evidence (v : FilingReview.Report) (h : v.documents = []) :
    submitted false v = .unknown ∧ submitted true v = .no := by
  simp [submitted,FilingReview.Report.filed,List.isEmpty,h,Evidence.ofOption,Evidence.meet]

theorem opposed (v : FilingReview.Report) (r : FilingReview.Row)
    (rs : List FilingReview.Row) (h : v.documents = r::rs) :
    submitted true v = .conflict := by
  simp [submitted,FilingReview.Report.filed,List.isEmpty,h,Evidence.ofOption,Evidence.meet]

structure Episode where
  obligation : Duty
  second : Event
  claim : Claim
  file : File
  act : Evidence
  deriving Repr, DecidableEq

inductive Problem where
  | noDischarge | notRepeat | unlinked | chronology
  deriving Repr, DecidableEq

def originalFile (z : Integrated.Report) (s : Supplement) (d : Duty) (e : Event) : File :=
  let view := (z.query s.source).regress
  let k := view.regress.awareness.getD {}
  let sent := s.dispatch.atCut (instant d.paid) (instant e)
  let got := s.delivery.atCut (instant d.paid) (instant e)
  let f : File := ⟨sent.1,sent.2, got.1.meet (Evidence.ofOption k.notifiedBefore),
    got.2, Evidence.ofOption k.knewOtherwise, s.avertible,
    Evidence.ofOption (view.regress.grounds.bind E.Grounds.refund)⟩
  f

def extract (z : Integrated.Report) (s : Supplement) : Except Problem Episode := do
  let some d := duty z s.discharge | throw .noDischarge
  let .eligible e c := FilingReview.basis z.answer.principal s.source | throw .notRepeat
  if c.debtor != d.debtor || c.holder != d.surety || e.debt != d.paid.debt ||
      e.id != s.source || c.source != e.id then throw .unlinked
  if !(before d.paid e && ordered s.dispatch s.delivery) then throw .chronology
  let f := Positions.restrict (instant d.paid) (instant e) s.dispatch s.delivery
    (originalFile z s d e)
  return ⟨d,e,c,f,submitted s.noDemand (z.query s.source).regress⟩




structure Observation where
  episode : Episode
  possible : List Rights
  state : Integrated.FilingStatus
  actual : Integrated.Routes
  agreed : Option Path
  dueToSurety : Option Money
  first : FilingReview.Effect
  proportional : FilingReview.Effect
  full : FilingReview.Effect
  deriving Repr, DecidableEq

def observe (z : Integrated.Report) (s : Supplement) (r : Reading) :
    Except Problem Observation := do
  let e ← extract z s
  let v := z.query s.source
  let ask := v.regress.effect .checkBalance
  return ⟨e, alternatives r e.file, z.filingStatus s.source,
    z.routes s.source .excess,z.answer.choice s.source,v.balance.dueToSurety,
    ask .firstReceipt,ask .proportional,ask .fullReceipt⟩


def inspect (request : Integrated.Request) (policy : Integrated.Policy)
    (s : Supplement) (r : Reading) :=
  (Integrated.evaluate request policy).map (fun z => observe z s r)

theorem public_iff (q : Integrated.Request) (p : Integrated.Policy)
    (s : Supplement) (r : Reading) (o : Observation) :
    inspect q p s r = .ok (.ok o) ↔
    ∃ z, Integrated.Recorded q z ∧ z.passes p = true ∧ observe z s r = .ok o := by
  simp only [← and_assoc, ← Integrated.graph]
  unfold inspect
  cases h : Integrated.evaluate q p <;> simp [Except.map,h]

theorem answers_iff (z : Integrated.Report) (s : Supplement)
    (r : Reading) (o : Observation) (ok : observe z s r = .ok o) (p : Rights) :
    p ∈ o.possible ↔ ∃ w, Extends o.episode.file w ∧ MayClaim r w p := by
  unfold observe at ok
  cases h : extract z s with
  | error e => simp [h, bind, Except.bind] at ok
  | ok e =>
    simp [h, bind, Except.bind,pure,Except.pure] at ok
    subst o
    exact alternatives_iff _ _ _

end Dogma.Repeat
