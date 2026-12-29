import Dogma.ReturnBeforeExpense



set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Dogma.Repeat.ReturnBeforeExpense
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison ready reconcile Ready Reconciled)
open Bundle (Rated)

structure Version where
  duty : Immediate.Answer
  letters : List Rated
  hearing : Hearing
  plan : Series.Version

def table (d : Dossier) (w : Version) :=
  Inbox.display d.packet d.question w.letters w.hearing w.plan

def versions (d : Dossier) :=
  match Inbox.read (comparison (basis d)) d.packet d.question with
  | .ok ⟨_,u,.ok xs⟩ => xs.bind fun v =>
    (Hearing.accepts d.packet d.question v.2).map (fun k => Version.mk u v.1 v.2 k)
  | _ => []

def JointFacts (d : Dossier) (w : Version) :=
  ∃ z, Inbox.Record (comparison (basis d)) d.packet d.question z w.duty ∧
    Inbox.full d.packet=true ∧ Inbox.Admissible d.packet w.letters ∧
    w.hearing=Inbox.packetAt (comparison (basis d)) d.packet d.question w.letters ∧
    Inbox.Schedule d.packet d.question z w.letters w.plan

theorem versions_iff (d w) : w ∈ versions d ↔ JointFacts d w := by
  simp only [JointFacts,← Inbox.schedule]
  constructor
  · intro m
    unfold versions at m
    split at m
    · next z u xs e =>
      obtain ⟨⟨ys,b⟩,a,j⟩ := Joint.collect.mp m
      obtain ⟨k,g,rfl⟩ := List.mem_map.mp j
      exact ⟨z,xs,e,a,g⟩
    · contradiction
  · rintro ⟨z,xs,e,a,g⟩
    rw [versions,e]
    exact Joint.collect.mpr ⟨(w.letters,w.hearing),a,List.mem_map.mpr ⟨w.plan,g,rfl⟩⟩

def diagnosis (d : Dossier) :=
  Integrated.evaluate (comparison d) strict



def apartFromTime (d : Dossier) :=
  match diagnosis d with
  | .ok _ => true
  | .error (.history (.payment a)) => early (some a.why)
  | _ => false

theorem apart_iff (d) : apartFromTime d=true ↔
    (∃ z, Integrated.Recorded (comparison d) z ∧ z.passes strict=true) ∨
    ∃ i j, diagnosis d=.error (.history (.payment ⟨i,j,.noReceipt⟩)) ∨
      ∃ n m, diagnosis d=.error (.history (.payment ⟨i,j,.incomplete n m⟩)) := by
  simp only [←Integrated.graph,diagnosis]
  unfold apartFromTime diagnosis
  cases h : Integrated.evaluate (comparison d) strict with
  | ok => simp
  | error e =>
    cases e with
    | checks => simp
    | history a =>
      cases a with
      | primary | format => simp
      | payment p => obtain ⟨i,j,k⟩ := p; cases k <;> simp [early]

def paperFree (d : Dossier) (r : Cash) :=
  d.prior.documents.all fun x => x.key != r.id && stampOf x != atEvent r.event

def inJournal (d : Dossier) (r : Cash) :=
  decide ((journal d).filter (fun e => e.id==r.id)=[r.event]) &&
  decide (d.prior.payouts.filter (fun e => e.id==r.id)=[r])

def frame (d : Dossier) (ns : List Note) :=
  ready d && d.prior.base.offers.isEmpty && simultaneous (actual d) d.packet &&
  apartFromTime d && (d.prior.payouts.all (paperFree d)) && (d.prior.payouts.all (inJournal d)) &&
  (ns.all fun x => decide (x.row ∈ d.prior.payouts)) &&
  (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Frame (d : Dossier) (ns : List Note) :=
  Ready d ∧ d.prior.base.offers=[] ∧ OneCut (actual d) d.packet ∧ apartFromTime d=true ∧
  (∀ r ∈ d.prior.payouts, ∀ x ∈ d.prior.documents, x.key≠r.id ∧ stampOf x≠atEvent r.event) ∧
  (∀ r ∈ d.prior.payouts, (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r]) ∧
  (∀ x ∈ ns, x.row ∈ d.prior.payouts) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem frame_iff (d ns) : frame d ns=true ↔ Frame d ns := by
  have allEmpty {α : Type} (xs : List α) : xs.isEmpty=true ↔ xs=[] := by
    cases xs <;> simp [List.isEmpty]
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [frame,Frame,Bool.and_eq_true,ReimbursementCost.ready_iff,allEmpty,simultaneous_iff,
    paperFree,inJournal,List.all_eq_true,bne_iff_ne,decide_eq_true_eq,nn,and_assoc]

def right (d : Dossier) (w : Version) := Hearing.rights d.packet d.question w.hearing
def locate (w : Version) (r : Cash) :=
  w.plan.course.filter fun a => Series.origin a==r.source


structure Inspection where
  row : Cash
  legacy : Option DerivedReturn.Fault
  referenceOK : Bool
  expense : Nat
  returned : Nat
  beforeDecision : Option Outcome
  attempt : Option (Except Pathway.Refusal Pathway.Book)
  deriving Repr

def inspectRow (d : Dossier) (ns : List Note) (w : Version) (past : List Cash) (r : Cash) : Inspection :=
  let oldFault := old d past r
  let ok := pinned d ns past r
  let cost := priorExpense d r
  let paid := total r.source past
  match locate w r with
  | [a] =>
    let h := atRow a.history past r
    let p := right d w a
    ⟨r,oldFault,ok,cost,paid,some (assess h d.question.plan p),
      some (transact d past r a.history p)⟩
  | _ => ⟨r,oldFault,ok,cost,paid,none,none⟩

def matchesCost (v : Option DerivedReturn.Fault) (cost : Nat) :=
  match v with
  | some .noReceipt => cost==0
  | some (.incomplete n m) => cost==m && decide (0<m ∧ m<n)
  | _ => true

def Inspection.pass (x : Inspection) : Bool :=
  x.referenceOK && matchesCost x.legacy x.expense && match x.attempt with
    | some (.ok y) => y.h.file.received==x.expense
    | _ => false

def RowLaw (d : Dossier) (ns : List Note) (w : Version) (past : List Cash) (r : Cash) :=
  Linked d ns past r ∧ matchesCost (old d past r) (priorExpense d r)=true ∧ ∃ a, locate w r=[a] ∧
    CanPay d past r a.history (right d w a) ∧
    (atRow a.history past r).file.received=priorExpense d r

theorem row_iff (d ns w past r) :
    (inspectRow d ns w past r).pass=true ↔ RowLaw d ns w past r := by
  unfold RowLaw
  rw [←pinned_iff]
  cases v : locate w r with
  | nil => simp [inspectRow,v,Inspection.pass]
  | cons a xs =>
    cases xs with
    | cons => simp [inspectRow,v,Inspection.pass]
    | nil =>
      have use (y) (e : transact d past r a.history (right d w a)=.ok y) :
          y.h.file.received=(atRow a.history past r).file.received := by
        have m := (Pathway.move_iff ..).mp e
        rw [m.2.2.2.2]; rfl
      simp only [inspectRow,v,Inspection.pass,Bool.and_eq_true,and_assoc,List.cons.injEq,
        and_true,exists_eq_left',←transact_iff]
      cases e : transact d past r a.history (right d w a) with
      | error => simp
      | ok y => simp [use _ e]

def audit (d : Dossier) (ns : List Note) (w : Version) (past : List Cash) :
    List Cash → List Inspection
  | [] => []
  | r::rs => inspectRow d ns w past r :: audit d ns w (past++[r]) rs

theorem originalRows (d ns w past rs) :
    (audit d ns w past rs).map Inspection.row=rs := by
  induction rs generalizing past with
  | nil => rfl
  | cons x xs ih =>
    rw [audit,List.map,ih]
    unfold inspectRow; split <;> rfl



theorem every_iff (d ns w past rs) :
    (audit d ns w past rs).all Inspection.pass=true ↔
      ∀ pre r post, rs=pre++r::post → RowLaw d ns w (past++pre) r := by
  induction rs generalizing past with
  | nil =>
    simp only [audit,List.all_nil,true_iff]
    intro pre r post e; cases pre <;> contradiction
  | cons x xs ih =>
    rw [audit,List.all_cons,Bool.and_eq_true,row_iff,ih]
    constructor
    · rintro ⟨f,g⟩ (_|⟨a,pre⟩) r post e
      · cases e; simpa using f
      · obtain ⟨rfl,tail⟩ := List.cons.inj e
        simpa [List.append_assoc] using g pre r post tail
    · intro f
      refine ⟨by simpa using f [] x xs rfl,?_⟩
      intro pre r post e
      simpa [List.append_assoc] using f (x::pre) r post (by simp [e])

def within (d : Dossier) (x : Item) :=
  let n := back d x.event.source
  match x.event.decision with
  | .due _ _ _ r => decide (n≤r)
  | _ => n==0

def Limit (d : Dossier) (x : Item) :=
  back d x.event.source=0 ∨ ∃ a k n r, x.event.decision=.due a k n r ∧ back d x.event.source≤r

theorem within_iff (d x) : within d x=true ↔ Limit d x := by
  cases e : x.event.decision <;> simp [within,Limit,e]
  constructor
  · intro h; exact Or.inr ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h⟩
  · rintro (h|⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h⟩)
    · rw [h]; exact Nat.zero_le _
    · exact h

def post (d : Dossier) (x : Item) : Item :=
  let n := back d x.event.source
  let o := match x.event.decision with
    | .due a k m r => Outcome.due a k m (r-n)
    | y => y
  {x with event:={x.event with regained:=n,decision:=o}}

def settled (d : Dossier) (w : Version) : Inbox.Result :=
  let t := table d w
  {t with items:=t.items.map (post d)}

def eligiblePlan (d : Dossier) (ns : List Note) (w : Version) :=
  reconcile (basis d) w.duty (table d w) &&
  (audit d ns w [] d.prior.payouts).all Inspection.pass &&
  (table d w).items.all (within d)

def Law (d : Dossier) (ns : List Note) (w : Version) :=
  Frame d ns ∧ JointFacts d w ∧ Reconciled (basis d) w.duty (table d w) ∧
  (∀ pre r post, d.prior.payouts=pre++r::post → RowLaw d ns w pre r) ∧
  ∀ x ∈ (table d w).items, Limit d x




structure Account where
  source : EventId
  suretyLeft : Nat
  received : Nat
  charged : Nat
  returned : Nat
  ahead : Nat
  decision : Outcome
  title : Option ReimbursementCost.Title
  deriving Repr, DecidableEq

def account (d : Dossier) (x : Item) : Account :=
  let n := ReimbursementCost.expense d.book x.event.source
  ⟨x.event.source,x.expense-x.event.paid,x.event.received,n,x.event.regained,
    x.event.regained-n,x.event.decision,ReimbursementCost.title d x⟩




structure Conditions where
  source : EventId
  evidence : Repeat.File
  taken : Facts
  permitted : Rights
  retentionPossible : Bool
  deriving DecidableEq, Repr

def conditionsAt (d : Dossier) (w : Version) (a : Series.Entry) : Conditions :=
  ⟨Series.origin a,a.history.e.file,a.row.facts,right d w a,
    (worlds a.history.e.file).any (fun f => !f.noRetention)⟩




structure Report where
  source : Dossier
  index : List Note
  strictResult : Except Integrated.Error Integrated.Report
  previous : ReimbursementCost.Report
  events : List Life.Event
  roleResult : Except Integrated.Error Integrated.Report
  checks : Bool
  trials : List (Version × List Inspection)
  accepted : List Version
  answers : List Inbox.Result
  accounts : List (List Account)
  conditions : List (List Conditions)

def review (d : Dossier) (ns : List Note := []) : Report :=
  let vs := versions d
  let good := if frame d ns then vs.filter (eligiblePlan d ns) else []
  ⟨d,ns,Integrated.evaluate (actual d) strict,ReimbursementCost.evaluateAt d,journal d,
   diagnosis d,frame d ns,vs.map (fun w => (w,audit d ns w [] d.prior.payouts)),
   good,good.map (settled d),good.map (fun w => (settled d w).items.map (account d)),
   good.map (fun w => w.plan.course.map (conditionsAt d w))⟩

theorem retained (d ns) :
    (review d ns).source=d ∧ (review d ns).events=journal d ∧
    (review d ns).strictResult=Integrated.evaluate (actual d) strict ∧
    (review d ns).previous=ReimbursementCost.evaluateAt d ∧
    (review d ns).roleResult=Integrated.evaluate (comparison d) strict := by
  repeat' first | apply And.intro | rfl

theorem accepted_iff (d ns w) : w ∈ (review d ns).accepted ↔ Law d ns w := by
  simp only [review,Law,←frame_iff,←versions_iff,←ReimbursementCost.reconcile_iff,←within_iff]
  by_cases h : frame d ns=true
  · simp only [if_true,List.mem_filter,eligiblePlan,Bool.and_eq_true,every_iff,
      List.nil_append,h,true_and,and_assoc]
    rw [List.all_eq_true]
  · simp [h]

theorem public_iff (d ns t) : t ∈ (review d ns).answers ↔
    ∃ w, Law d ns w ∧ settled d w=t := by
  change t ∈ (review d ns).accepted.map (settled d) ↔ _
  simp only [List.mem_map,accepted_iff]




def beforePayment (i : Integrated.Request) (s : Packet) (q : Question) (ns : List Note) :=
  review ⟨i,⟨[],[],[],[]⟩,s,q⟩ ns

theorem original_iff (i s q ns answer) :
    (beforePayment i s q ns).strictResult=answer ↔ Integrated.evaluate i strict=answer := by
  have raw : actual ⟨i,⟨[],[],[],[]⟩,s,q⟩=i := by
    simp [actual,ReimbursementCost.expand,ReimbursementCost.Dossier.events]
  change Integrated.evaluate (actual ⟨i,⟨[],[],[],[]⟩,s,q⟩) strict=answer ↔ _
  rw [raw]

end Dogma.Repeat.ReturnBeforeExpense
