import Dogma.ReimbursementCost



set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 2000

namespace Dogma.Repeat.ReimbursementCost
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open Slice.Resolution.Next (Transfer)

abbrev View := ReturnToDebtor.View

structure Dossier where
  prior : Integrated.Request
  book : Book
  packet : Packet
  question : Question

def Dossier.terms (d : Dossier) := d.prior.base.story.raw.terms
def Dossier.events (d : Dossier) := d.prior.base.story.raw.events

def untilCut {α : Type} (t : Moment) (whenAt : α → Moment) (xs : List α) :=
  xs.filter fun x => (whenAt x).through t

def Book.snapshot (b : Book) (t : Moment) : Book :=
  ⟨untilCut t Lot.available b.lots, untilCut t Paper.issued b.papers,
   untilCut t Debit.time b.other, untilCut t Payment.time b.rows⟩



def snapshot (d : Dossier) : Dossier :=
  let t := d.packet.asOf
  let i := d.prior
  let s := i.base.story
  let raw := {s.raw with events:=untilCut t atEvent d.events}
  let core := {i with
    base:={i.base with story:={s with raw:=raw}},
    documents:=untilCut t stampOf i.documents,
    payouts:=untilCut t (fun p => atEvent p.event) i.payouts}
  let ms := (known t d.packet.mail).map fun m => {m with got:=arrival t m}
  ⟨core,d.book.snapshot t,{d.packet with mail:=ms},d.question⟩

structure More where
  events : List Life.Event := []
  documents : List Integrated.Document := []
  payouts : List DerivedReturn.Payout := []
  mail : List Message := []
  money : Book := ⟨[],[],[],[]⟩

def extend (d : Dossier) (x : More) : Dossier :=
  let i := d.prior
  let s := i.base.story
  let b := d.book
  let w := x.money
  let raw := {s.raw with events:=d.events++x.events}
  let core := {i with
    base:={i.base with story:={s with raw:=raw}},
    documents:=i.documents++x.documents,payouts:=i.payouts++x.payouts}
  ⟨core,⟨b.lots++w.lots,b.papers++w.papers,b.other++w.other,b.rows++w.rows⟩,
    {d.packet with mail:=d.packet.mail++x.mail},d.question⟩

def Later {α : Type} (t : Moment) (f : α → Moment) (xs : List α) :=
  ∀ x ∈ xs, t.earlier (f x)=true

def Future (t : Moment) (x : More) :=
  Later t atEvent x.events ∧ Later t stampOf x.documents ∧
  Later t (fun p => atEvent p.event) x.payouts ∧
  (∀ m ∈ x.mail, t.earlier m.sent.time=true ∧ ∀ a, m.got=some a → t.earlier a.time=true) ∧
  Later t Lot.available x.money.lots ∧ Later t Paper.issued x.money.papers ∧
  Later t Debit.time x.money.other ∧ Later t Payment.time x.money.rows

theorem omit {α : Type} (f : α → Bool) (xs ys : List α)
    (h : ∀ y ∈ ys, f y≠true) : (xs++ys).filter f=xs.filter f := by
  induction xs with
  | nil => exact List.filter_eq_nil.mpr h
  | cons a xs ih =>
    change (a::(xs++ys)).filter f=_
    simp only [List.filter_cons,ih]

theorem late {t u : Moment} (a : t.earlier u=true) : u.through t≠true := by
  intro h
  have e := Inbox.earlier_of_through h a
  simp [Moment.before_iff] at e

theorem omitLater {α : Type} {t : Moment} {f : α → Moment} {ys : List α}
    (xs : List α) (h : Later t f ys) : untilCut t f (xs++ys)=untilCut t f xs :=
  omit _ xs ys (fun y m => late (h y m))

theorem future_snapshot (d : Dossier) (x : More) (h : Future d.packet.asOf x) :
    snapshot (extend d x)=snapshot d := by
  obtain ⟨a,b,c,k,e,f,g,j⟩ := h
  have ms : known d.packet.asOf (d.packet.mail++x.mail)=known d.packet.asOf d.packet.mail := by
    apply omit
    intro y m
    obtain ⟨s,n⟩ := k y m
    have v := Bool.eq_false_iff.mpr (late s)
    cases z : y.got with
    | none => simp [Immediate.recorded,Immediate.visible,arrival,v,z]
    | some t =>
      have w := Bool.eq_false_iff.mpr (late (n _ z))
      simp [Immediate.recorded,Immediate.visible,arrival,v,z,w]
  simp only [snapshot,extend,Book.snapshot,Dossier.events,omitLater _ a,omitLater _ b,
    omitLater _ c,ms,omitLater _ e,omitLater _ f,omitLater _ g,omitLater _ j]




def role (r : Payment) : Transfer :=
  let w := r.wire
  ⟨w.id,w.order,w.debt,w.debtor,w.recipient,w.debtor,w.amount,w.source,w.way⟩

def expand (d : Dossier) (project : Payment → Transfer) : Integrated.Request :=
  let i := d.prior
  let s := i.base.story
  let raw := {s.raw with events:=d.events++d.book.rows.map (fun r => (project r).entry r.day)}
  let rules := {s.rules with
    reimbursements:=s.rules.reimbursements++d.book.rows.map (fun r => r.wire.mark)}
  {i with base:={i.base with story:={s with raw:=raw,rules:=rules}}}

def actual (d : Dossier) := expand d Payment.wire
def comparison (d : Dossier) := expand d role

theorem unchanged (d : Dossier) :
    (actual d).base.story.raw.events=d.events++d.book.rows.map Payment.actual ∧
    (comparison d).base.story.raw.events=d.events++d.book.rows.map (fun r => (role r).entry r.day) ∧
    (comparison d).base.story.rules=(actual d).base.story.rules ∧
    (comparison d).documents=(actual d).documents ∧
    (comparison d).payouts=(actual d).payouts ∧
    (comparison d).base.offers=(actual d).base.offers ∧
    (comparison d).base.awareness=(actual d).base.awareness ∧
    (comparison d).base.facts=(actual d).base.facts := by
  repeat' first | apply And.intro | rfl

theorem personal (d : Dossier)
    (p : ∀ r ∈ d.book.rows, r.wire.payer=r.wire.debtor) : actual d=comparison d := by
  have h : d.book.rows.map (fun r => r.wire.entry r.day)=
      d.book.rows.map (fun r => (role r).entry r.day) := by
    revert p
    induction d.book.rows with
    | nil => intro; rfl
    | cons r rs ih =>
      intro p
      have a := p r (.head _)
      rw [List.map,List.map,ih (fun x m => p x (.tail _ m))]
      simp only [role,Slice.Resolution.Next.Transfer.entry,a]
  unfold actual comparison expand
  dsimp only
  rw [h]

theorem employeeIsDifferent (r : Payment) (h : r.wire.payer≠r.wire.debtor) :
    r.actual≠(role r).entry r.day ∧ r.actual.fact=.paid r.wire.payer r.wire.recipient
      r.wire.debtor r.wire.amount ∧ atEvent r.actual=atEvent ((role r).entry r.day) ∧
      r.wire.mark=(role r).mark := by
  refine ⟨fun e => h ?_,rfl,rfl,rfl⟩
  exact (Fact.paid.inj (congrArg Life.Event.fact e)).1



def documented (d : Dossier) :=
  decide (d.prior.base.story.rules.reimbursements=[]) && verify d.terms d.events d.book

def Documented (d : Dossier) :=
  d.prior.base.story.rules.reimbursements=[] ∧ Verified d.terms d.events d.book

theorem documented_iff (d) : documented d=true ↔ Documented d := by
  simp only [documented,Documented,verify_iff,Bool.and_eq_true,decide_eq_true_eq]

def ready (d : Dossier) := documented d && d.book.rows.all (own d.book)

def Ready (d : Dossier) := Documented d ∧ ∀ r ∈ d.book.rows, own d.book r=true

theorem ready_iff (d) : ready d=true ↔ Ready d := by
  simp only [ready,Ready,documented_iff,List.all_eq_true,Bool.and_eq_true]



theorem evidence_iff (d) : ready d=true ↔ Documented d ∧
    ∀ r ∈ d.book.rows, ∃ l ∈ d.book.lots, Backed r.debit l ∧ l.owner=r.wire.debtor ∧
      ((r.wire.payer=r.wire.debtor ∧ r.authority=none) ∨
        (r.wire.payer≠r.wire.debtor ∧ ∃ p ∈ d.book.papers, Mandate r l p ∧ p.kind=.instruction)) := by
  rw [ready_iff,Ready]
  apply and_congr_right
  intro v
  exact ⟨fun g r m => (attributable v.2 m).mp (g r m),
    fun g r m => (attributable v.2 m).mpr (g r m)⟩

def marks (d : Dossier) (id : EventId) :=
  (d.book.rows.filter (fun r => r.wire.source==id)).map (fun r => r.wire.mark)

def repaid (d : Dossier) (id : EventId) :=
  countBy DerivedReturn.Payout.source DerivedReturn.Payout.amount id d.prior.payouts

def align (d : Dossier) (t : Inbox.Result) (x : View) :=
  let id := x.event.source
  decide (Inbox.Only.rows t id=[x]) &&
  (d.events.any fun e => e.id==id && e.debt==d.terms.debt &&
    decide (0<face d.terms e) && face d.terms e==x.expense) &&
  x.debtor==d.terms.original && x.creditor==d.terms.creditor &&
  x.event.used==marks d id && x.direct==0 &&
  x.event.received==received id d.book.rows && x.event.paid==received id d.book.rows &&
  x.event.regained==repaid d id

def Aligned (d : Dossier) (t : Inbox.Result) (x : View) :=
  let id := x.event.source
  Inbox.Only.Unique t id x ∧
  (∃ e ∈ d.events, e.id=id ∧ e.debt=d.terms.debt ∧ 0<face d.terms e ∧ face d.terms e=x.expense) ∧
  x.debtor=d.terms.original ∧ x.creditor=d.terms.creditor ∧
  x.event.used=marks d id ∧ x.direct=0 ∧
  x.event.received=received id d.book.rows ∧ x.event.paid=received id d.book.rows ∧
  x.event.regained=repaid d id

def reconcile (d : Dossier) (u : Immediate.Answer) (t : Inbox.Result) :=
  u.duty.debtor==d.terms.original && u.duty.surety==d.terms.surety &&
  u.duty.paid.debt==d.terms.debt &&
  t.items.all (align d t) &&
  d.book.rows.all fun r => t.items.any fun x => x.event.source==r.wire.source

def Reconciled (d : Dossier) (u : Immediate.Answer) (t : Inbox.Result) :=
  u.duty.debtor=d.terms.original ∧ u.duty.surety=d.terms.surety ∧
  u.duty.paid.debt=d.terms.debt ∧
  (∀ x ∈ t.items, Aligned d t x) ∧
  ∀ r ∈ d.book.rows, ∃ x ∈ t.items, x.event.source=r.wire.source

theorem reconcile_iff (d u t) : reconcile d u t=true ↔ Reconciled d u t := by
  simp only [reconcile,Reconciled,align,Aligned,List.all_eq_true,List.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,Inbox.Only.only_iff,beq_iff_eq,and_assoc]




def candidates (d : Dossier) (u : Immediate.Answer) (ts : List Inbox.Result) :=
  ts.filter (reconcile d u)

def compareAt (d : Dossier) :=
  if ready d then
    some ((Inbox.review (comparison d) d.packet d.question).2.map fun p =>
      (p.1,p.2.map (candidates d p.1)))
  else none

def Gives (d : Dossier) (u : Immediate.Answer) (t : Inbox.Result) :=
  ∃ ts, compareAt d=some (.ok (u,.ok ts)) ∧ t ∈ ts

def SameCase (d : Dossier) (u : Immediate.Answer) (t : Inbox.Result) :=
  Ready d ∧ Reconciled d u t ∧
  ∃ z ys b k, Inbox.Record (comparison d) d.packet d.question z u ∧
    Inbox.full d.packet=true ∧ Inbox.Admissible d.packet ys ∧
    b=Inbox.packetAt (comparison d) d.packet d.question ys ∧
    Inbox.Schedule d.packet d.question z ys k ∧ Inbox.display d.packet d.question ys b k=t

theorem gives_iff (d u t) : Gives d u t ↔
    Ready d ∧ Reconciled d u t ∧
    ∃ ts, (Inbox.review (comparison d) d.packet d.question).2=.ok (u,.ok ts) ∧ t ∈ ts := by
  unfold Gives
  rw [←ready_iff,←reconcile_iff]
  cases a : ready d with
  | false => simp [compareAt,a]
  | true =>
    cases k : (Inbox.review (comparison d) d.packet d.question).2 with
    | error => simp [compareAt,a,k,Except.map]
    | ok p =>
      obtain ⟨w,r⟩ := p
      cases r with
      | error => simp [compareAt,a,k,Except.map]
      | ok ts =>
        simp only [compareAt,a,k,if_true,Except.map,Option.some.injEq,Except.ok.injEq,
          Prod.mk.injEq,true_and]
        constructor
        · rintro ⟨rs,⟨rfl,rfl⟩,m⟩
          obtain ⟨j,v⟩ := List.mem_filter.mp m
          exact ⟨v,ts,⟨rfl,rfl⟩,j⟩
        · rintro ⟨v,rs,⟨rfl,rfl⟩,m⟩
          exact ⟨_,⟨rfl,rfl⟩,List.mem_filter.mpr ⟨m,v⟩⟩

theorem graph (d u t) : Gives d u t ↔ SameCase d u t := by
  rw [gives_iff,Inbox.graph,SameCase]
  simp only [Inbox.schedule,and_assoc]

variable {d : Dossier} {u : Immediate.Answer} {t : Inbox.Result}
  {r : Payment} {x : View}

theorem oneHistory (h : Gives d u t) :
    ∃ z ys b k π, Inbox.Accepted (comparison d) d.packet d.question z u ys b k ∧
      Inbox.display d.packet d.question ys b k=t ∧
      Integrated.evaluate (comparison d) strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across (comparison d).input z.answer π ∧
      (Inbox.review (comparison d) d.packet d.question).1=.ok (k.course.map replay) ∧
      k.course≠[] ∧ k.course.map Series.origin=Series.sources z u.duty := by
  obtain ⟨_,_,a⟩ := (gives_iff ..).mp h
  obtain ⟨z,ys,b,k,v,f⟩ := (Inbox.graph ..).mp a
  obtain ⟨π,_,j,w,m,_,_,_,ne,g,y,_⟩ := Inbox.sameBook v
  exact ⟨z,ys,b,k,π,v,f,j,w,m,Inbox.projected v,ne,g.trans y⟩

theorem money (h : Gives d u t) (m : x ∈ t.items) :
    Aligned d t x ∧
    cost d.terms d.events d.book x.event.source=some x.event.received ∧
    x.event.received=expense d.book x.event.source := by
  obtain ⟨a,g,_⟩ := (gives_iff ..).mp h
  have v := a.1.2
  have p := g.2.2.2.1 _ m
  have eq := (equal_iff v x.event.source).mpr (fun y j _ => a.2 y j)
  have k := eq.trans p.2.2.2.2.2.2.1.symm
  exact ⟨p,(cost_iff ..).mpr ⟨v,k⟩,k.symm⟩

theorem notGift (m : r ∈ d.book.rows) (g : funding d.book r=.gift) :
    compareAt d=none := by
  have n : ready d≠true := by
    intro ok
    have e := ((ready_iff d).mp ok).2 r m
    simp only [funding,e,if_true] at g
    split at g <;> contradiction
  exact if_neg n

theorem atMark (h : Gives d u t) (p : r ∈ d.book.rows) (m : x ∈ t.items)
    (e : x.event.source=r.wire.source) : r.wire.mark ∈ x.event.used := by
  rw [(money h m).1.2.2.2.2.1]
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨p,(beq_iff_eq ..).mpr e.symm⟩,rfl⟩



theorem reverseMark (h : Gives d u t) (m : x ∈ t.items) (a : Model.Recourse) :
    a ∈ x.event.used ↔
      ∃ r ∈ d.book.rows, r.wire.source=x.event.source ∧ r.wire.mark=a := by
  rw [(money h m).1.2.2.2.2.1]
  simp only [marks,List.mem_map,List.mem_filter,beq_iff_eq,and_assoc]




theorem correspondence (h : Gives d u t) :
    ∃ z ys b k, Inbox.Accepted (comparison d) d.packet d.question z u ys b k ∧
      Inbox.display d.packet d.question ys b k=t ∧
      ∀ r ∈ d.book.rows,
        ((actual d).base.story.raw.events.filter (fun e => e.id==r.wire.id)=[r.actual]) ∧
        (∃ l ∈ d.book.lots, Backed r.debit l ∧ l.owner=r.wire.debtor ∧
          (r.wire.payer≠r.wire.debtor → ∃ p ∈ d.book.papers, Mandate r l p ∧ p.kind=.instruction)) ∧
        ∃ a ∈ k.course, Series.origin a=r.wire.source ∧
          r.wire.mark ∈ a.history.actual.payments ∧
          a.history.pick d.question.plan.election=some .repeatRegress ∧
          Slice.Resolution.Next.Posted (comparison d) z (role r) r.day := by
  obtain ⟨v,align,ok⟩ := (gives_iff ..).mp h
  obtain ⟨z,ys,b,k,same,eq⟩ := (Inbox.graph ..).mp ok
  obtain ⟨_,_,ev,_,_,_,_,_,_,_,_,all⟩ := Inbox.sameBook same
  have recd := (Integrated.graph.mp ev).1
  refine ⟨z,ys,b,k,same,eq,?_⟩
  intro r m
  have vf := v.1.2
  have key := vf.2.2.2.2.2.1
  have present : r.actual ∈ d.events++d.book.rows.map Payment.actual :=
    List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨r,m,rfl⟩)
  refine ⟨key _ present,?_,?_⟩
  · obtain ⟨l,j,f,o,w⟩ := (attributable vf m).mp (v.2 r m)
    exact ⟨l,j,f,o,fun a => (w.resolve_left fun g => a g.1).2⟩
  · obtain ⟨x,mx,ex⟩ := align.2.2.2.2 r m
    have used := atMark h m mx ex
    rw [←eq] at mx
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,c,_,f⟩ := all a ma
    have mem : r.wire.mark ∈ a.history.actual.payments := used
    have picked := bindingPayment _ d.question.plan.election _
      (Pair.actual _ _ _ _ recd f _ mem).2.1 mem
    have path : r.wire.mark.path=.repeatRegress := (perRow vf m).1.2.2.2.1
    rw [path] at picked
    refine ⟨a,ma,ex,mem,picked,
      Slice.Resolution.Next.deposited _ _ recd _ _ f _ _ ?_ mem⟩
    exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨r,m,rfl⟩)

theorem hasRow {id : EventId} {rs : List Payment} (p : 0<received id rs) :
    ∃ r ∈ rs, r.wire.source=id := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x.wire.source=id
    · exact ⟨x,.head _,e⟩
    · simp [received,countBy,e] at p
      obtain ⟨y,m,h⟩ := ih p
      exact ⟨y,.tail _ m,h⟩



theorem rights (h : Gives d u t) (m : x ∈ t.items) (p : 0<x.event.received) :
    x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
    x.direct=0 ∧ x.event.received=x.event.paid ∧ x.event.paid≤x.expense := by
  obtain ⟨v,_,ok⟩ := (gives_iff ..).mp h
  have rc := (money h m).1.2.2.2.2.2.2.1
  obtain ⟨r,j,key⟩ := hasRow (rc ▸ p : 0<received x.event.source d.book.rows)
  have used := atMark h j m key.symm
  have path : r.wire.mark.path=.repeatRegress := (perRow v.1.2 j).1.2.2.2.1
  obtain ⟨z,ys,b,k,same,rfl⟩ := (Inbox.graph ..).mp ok
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,ev,_,_,_,_,_,_,_,_,all⟩ := Inbox.sameBook same
  obtain ⟨_,c,_,f⟩ := all a ma
  have used' : r.wire.mark ∈ a.history.actual.payments := used
  have picked := bindingPayment _ d.question.plan.election _
    (Pair.actual _ _ _ _ (Integrated.graph.mp ev).1 f _ used').2.1 used'
  rw [path] at picked
  obtain ⟨_,_,_,g,n⟩ := Inbox.determined same ma
  have yes : a.history.permitted d.question.plan.election (Hearing.rights d.packet d.question b a)=true := by
    by_cases e : a.history.permitted d.question.plan.election (Hearing.rights d.packet d.question b a)=true
    · exact e
    · rw [assess,if_neg e] at g
      exact False.elim (n g.symm)
  exact ⟨picked,(ReturnToDebtor.cashOnly ..).mp ((validPayment _ _ _ picked).mp yes)⟩
end Dogma.Repeat.ReimbursementCost
