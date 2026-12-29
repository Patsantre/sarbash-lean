import Dogma.PaperTotalRow




set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Dogma.Repeat.ReturnBeforeExpense.PaperTotal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense)

open ReimbursementCost (reconcile Reconciled)

def focus (w : Version) (j : EventId) :=
  w.plan.course.filter fun a => Series.origin a==j

def finding (d : Dossier) (b : Pairing) (w : Version) : Finding :=
  match focus w b.source with
  | [a] => diagnose d a.history b
  | _ => .collision

def coversBack (d : Dossier) (a : Series.Entry) (t : Award) :=
  let n := back d t.source
  n==0 || (accrual a.history d.question.plan.trigger t).toOption.any (fun m => decide (n≤m))

def Covered (d : Dossier) (a : Series.Entry) (t : Award) :=
  back d t.source=0 ∨ ∃ n, Accrued a.history d.question.plan.trigger t n ∧ back d t.source≤n

theorem covered_iff (d a t) : coversBack d a t=true ↔ Covered d a t := by
  unfold coversBack Covered
  simp only [←accrual_iff]
  cases accrual a.history d.question.plan.trigger t <;> simp [Except.toOption,Option.any]



def compatible (d : Dossier) (w : Version) :=
  decide (d.question.unit=.together → Path.repeatRegress ∈ (table d w).common)

def fits (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry) (t : Award) :=
  reconcile (basis d) w.duty (table d w) &&
  compatible d w && enabled a.history d.question.plan (right d w a) t &&
  coversBack d a t &&
  (table d w).items.all (fun x => x.event.source==t.source || within d x) &&
  walk d ns w a t [] d.prior.payouts

def Fits (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry) (t : Award) :=
  Reconciled (basis d) w.duty (table d w) ∧
  (d.question.unit=.together → Path.repeatRegress ∈ (table d w).common) ∧
  Enabled a.history d.question.plan (right d w a) t ∧
  Covered d a t ∧
  (∀ x ∈ (table d w).items, x.event.source=t.source ∨ Limit d x) ∧
  ∀ pre r post, d.prior.payouts=pre++r::post → RowOK d ns w a t pre r

theorem fits_iff (d ns w a t) : fits d ns w a t=true ↔ Fits d ns w a t := by
  simp only [fits,Fits,ReimbursementCost.reconcile_iff,compatible,enabled_iff,covered_iff,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    within_iff,walk_iff,List.nil_append,and_assoc]

structure Extension where
  base : Version
  entry : Series.Entry
  award : Award

def attempt (d : Dossier) (ns : List Note) (b : Pairing) (w : Version) : List Extension :=
  match focus w b.source with
  | [a] =>
    match diagnose d a.history b with
    | .admitted t => if fits d ns w a t then [⟨w,a,t⟩] else []
    | _ => []
  | _ => []

theorem attempt_iff (d ns b w x) : x ∈ attempt d ns b w ↔
    x.base=w ∧ focus w b.source=[x.entry] ∧ Checked d x.entry.history b ∧
      Measured b x.entry.history.e.claim.limit x.award ∧ fits d ns w x.entry x.award=true := by
  constructor
  · intro mem
    unfold attempt at mem
    split at mem
    · next a eq =>
      split at mem
      · next t ev =>
        split at mem
        · next yes =>
          have ex : x=⟨w,a,t⟩ := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
          subst x
          obtain ⟨checked,sz⟩ := (diagnose_iff ..).mp ev
          exact ⟨rfl,eq,checked,sz,yes⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨rfl,loc,ck,sz,f⟩
    rw [attempt,loc]
    simp only [(diagnose_iff d x.entry.history b x.award).mpr ⟨ck,sz⟩,if_pos f]
    exact .head _

def choices (d : Dossier) (ns : List Note) (v : Numbering) (b : Pairing) :=
  if frame d ns && numbers d v then (versions d).bind (attempt d ns b) else []

structure Admissible (d : Dossier) (ns : List Note) (v : Numbering) (b : Pairing)
    (x : Extension) : Prop where
  frameOK : Frame d ns
  numbering : Numbers d v
  original : JointFacts d x.base
  located : focus x.base b.source=[x.entry]
  papers : Checked d x.entry.history b
  size : Measured b x.entry.history.e.claim.limit x.award
  allCosts : Fits d ns x.base x.entry x.award

theorem choices_iff (d ns v b x) : x ∈ choices d ns v b ↔ Admissible d ns v b x := by
  constructor
  · intro m
    unfold choices at m
    split at m
    · next yes =>
      obtain ⟨w,j,h⟩ := Joint.collect.mp m
      obtain ⟨rfl,loc,pp,sz,all⟩ := (attempt_iff ..).mp h
      obtain ⟨fr,nums⟩ := (Bool.and_eq_true ..).mp yes
      exact ⟨(frame_iff ..).mp fr,(numbers_iff ..).mp nums,(versions_iff ..).mp j,loc,pp,sz,
        (fits_iff ..).mp all⟩
    · contradiction
  · rintro ⟨fr,no,base,loc,pp,sz,all⟩
    rw [choices,if_pos ((Bool.and_eq_true ..).mpr ⟨(frame_iff ..).mpr fr,(numbers_iff ..).mpr no⟩)]
    exact Joint.collect.mpr ⟨x.base,(versions_iff ..).mpr base,
      (attempt_iff ..).mpr ⟨rfl,loc,pp,sz,(fits_iff ..).mpr all⟩⟩

def finish (d : Dossier) (x : Extension) :=
  {x.entry.history with returned:=back d x.award.source}



def revise (d : Dossier) (x : Extension) (y : Item) : Item :=
  let z := post d y
  if y.event.source=x.award.source then
    {z with event:={z.event with elected:=some .repeatRegress, decision:=decideAt (finish d x) d.question.plan (right d x.base x.entry) x.award}}
  else z

def result (d : Dossier) (x : Extension) : Inbox.Result :=
  let ts := table d x.base
  {ts with common:=ts.common.filter (· == .repeatRegress),items:=ts.items.map (revise d x)}

inductive Mode where
  | single
  | paired (b : Pairing)
  deriving Repr, DecidableEq



structure Output where
  original : Report
  readings : List Finding
  extra : List Extension
  answers : List Inbox.Result
  accounts : List (List Account)

def run (d : Dossier) (ns : List Note) (m : Mode) (v := Numbering.reservedKey) : Output :=
  let oldReport := review d ns
  match m with
  | .single =>
    if numbers d v then ⟨oldReport,[],[],oldReport.answers,oldReport.accounts⟩
    else ⟨oldReport,[],[],[],[]⟩
  | .paired b =>
    let xs := choices d ns v b
    let ys := xs.map (result d)
    ⟨oldReport,(versions d).map (finding d b),xs,ys,ys.map fun z => z.items.map (account d)⟩

theorem single_preserved (d ns) :
    run d ns .single=.mk (review d ns) [] [] (review d ns).answers (review d ns).accounts := rfl

theorem single_iff (d ns v y) : y ∈ (run d ns .single v).answers ↔
    Numbers d v ∧ ∃ w, Law d ns w ∧ ReturnBeforeExpense.settled d w=y := by
  rw [←numbers_iff,←public_iff]
  cases e : numbers d v <;> simp [run,e]

theorem paired_iff (d ns b v y) : y ∈ (run d ns (.paired b) v).answers ↔
    ∃ x, Admissible d ns v b x ∧ result d x=y := by
  simp only [run,List.mem_map,choices_iff]

theorem accounts_iff (d ns b v ys) : ys ∈ (run d ns (.paired b) v).accounts ↔
    ∃ x, Admissible d ns v b x ∧ (result d x).items.map (account d)=ys := by
  simp only [run,List.map_map,List.mem_map,choices_iff,Function.comp_apply]

theorem retained (d ns m v) :
    (run d ns m v).original=review d ns ∧
    (run d ns m v).original.events=journal d ∧
    (run d ns m v).original.strictResult=Integrated.evaluate (actual d) strict := by
  cases m with
  | single => cases e : numbers d v <;> simp only [run,e] <;> repeat' first | apply And.intro | rfl
  | paired => exact ⟨rfl,rfl,rfl⟩


variable {d : Dossier} {ns : List Note} {v : Numbering} {b : Pairing} {x : Extension}

theorem admission (h : Admissible d ns v b x) :
    diagnose d x.entry.history b=.admitted x.award :=
  (diagnose_iff ..).mpr ⟨h.papers,h.size⟩

theorem member (h : Admissible d ns v b x) :
    x.entry ∈ x.base.plan.course ∧ x.award.source=Series.origin x.entry ∧
    x.award.source=b.source := by
  have p : x.entry ∈ focus x.base b.source := by rw [h.located]; exact .head _
  have s := (bounds (admission h)).1
  exact ⟨(List.mem_filter.mp p).1,s,s.trans h.papers.1.symm⟩

theorem basisAccepted (h : Admissible d ns v b x) :
    ∃ z, Inbox.Accepted (comparison (basis d)) d.packet d.question z x.base.duty
      x.base.letters x.base.hearing x.base.plan := by
  simp only [Inbox.schedule]; exact h.original

theorem baseMoney (h : Admissible d ns v b x) :
    ReimbursementCost.Gives (basis d) x.base.duty (table d x.base) := by
  obtain ⟨z,g⟩ := basisAccepted h
  exact (ReimbursementCost.gives_iff ..).mpr
    ⟨h.frameOK.1,h.allCosts.1,(Inbox.graph ..).mpr ⟨z,_,_,_,g,rfl⟩⟩

theorem held (h : Admissible d ns v b x) :
    (right d x.base x.entry).regress=true ∧ x.entry.row.facts.noRetention=true ∧
    (d.question.basis=.atExpense ∨
     Inbox.Breach d.packet x.base.letters d.question.plan.notice.trigger) := by
  obtain ⟨_,g⟩ := basisAccepted h
  obtain ⟨law,_,reg⟩ := Inbox.rightsAtCost g (member h).1
  have z := h.allCosts.2.2.1.2.2.1
  exact ⟨z,(law.2.mp (reg.mp z).1).1,(reg.mp z).2⟩

theorem unchangedMoney (d x y) :
    let z := revise d x y
    z.event.source=y.event.source ∧ z.event.paid=y.event.paid ∧
    z.event.received=y.event.received ∧ z.event.regained=back d y.event.source ∧
    z.event.used=y.event.used ∧ z.event.document=y.event.document ∧
    z.expense=y.expense ∧ z.direct=y.direct ∧ z.debtor=y.debtor ∧ z.creditor=y.creditor := by
  dsimp only [revise]; split <;> repeat' first | apply And.intro | rfl

theorem money (h : Admissible d ns v b x) {z} (m : z ∈ (result d x).items) :
    z.event.received=expense d.book z.event.source ∧ z.event.paid=z.event.received ∧
    z.event.regained=back d z.event.source ∧ z.direct=0 ∧
    z.debtor=d.terms.original ∧ z.creditor=d.terms.creditor ∧
    ∀ u, u ∈ z.event.used ↔
      ∃ r ∈ d.book.rows, r.wire.source=z.event.source ∧ r.wire.mark=u := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨src,paid,rc,rg,us,_,_,dir,db,cr⟩ := unchangedMoney d x y
  rw [src,paid,rc,rg,us,dir,db,cr]
  obtain ⟨⟨_,_,i,k,_,zero,a,c,_⟩,_,e⟩ := ReimbursementCost.money (baseMoney h) j
  exact ⟨e,c.trans a.symm,rfl,zero,i,k,fun _ => ReimbursementCost.reverseMark (baseMoney h) j _⟩



theorem onePlan (h : Admissible d ns v b x) :
    ∃ z π, Inbox.Accepted (comparison (basis d)) d.packet d.question z x.base.duty
      x.base.letters x.base.hearing x.base.plan ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (comparison (basis d)).input z.answer π ∧
      x.base.plan.course≠[] ∧
      (result d x).items.map (fun y => y.event.source)=Series.sources z x.base.duty.duty ∧
      ∀ a ∈ x.base.plan.course, ∀ c ∈ x.base.plan.course, Series.origin a≠Series.origin c →
        ∀ u ∈ a.history.actual.payments, ∀ w ∈ c.history.actual.payments,
          u.payment≠w.payment ∧ (d.question.unit=.together → u.path=w.path) := by
  obtain ⟨z,g⟩ := basisAccepted h
  obtain ⟨π,_,_,k,l,_,_,_,ne,ids,sy,_⟩ := Inbox.sameBook g
  refine ⟨z,π,g,k,l,ne,?_,fun _ i _ j e _ a _ c => Inbox.onceOnly g i j e a c⟩
  have eq : (fun y => (revise d x y).event.source) = (fun y : Item => y.event.source) :=
    funext fun y => (unchangedMoney d x y).1
  change ((table d x.base).items.map (revise d x)).map _=_
  rw [List.map_map,show (fun y : Item => y.event.source) ∘ revise d x = _ from eq]
  simp only [table,Inbox.display,List.map_map]; exact ids.trans sy

theorem common_iff (h : Admissible d ns v b x) (p : Path) :
    p ∈ (result d x).common ↔ p=.repeatRegress ∧
      ∀ a ∈ x.base.plan.course,
        (∀ q, a.history.pick d.question.plan.election=some q → q=.repeatRegress) ∧
        (right d x.base a).regress=true := by
  obtain ⟨_,g⟩ := basisAccepted h
  change p ∈ (Hearing.active d.packet d.question x.base.hearing x.base.plan).filter _ ↔ _
  rw [List.mem_filter,beq_iff_eq,Inbox.shared g]
  by_cases e : p=.repeatRegress
  · subst p; simp [right]
  · simp [e]

theorem together (h : Admissible d ns v b x) (group : d.question.unit=.together) :
    .repeatRegress ∈ (result d x).common ∧
      ∀ y ∈ (result d x).items, y.event.permitted.regress=true ∧
        ∀ p, y.event.elected=some p → p=.repeatRegress := by
  have mem : Path.repeatRegress ∈ (result d x).common :=
    List.mem_filter.mpr ⟨h.allCosts.2.1 group,by rfl⟩
  refine ⟨mem,?_⟩
  intro y m
  obtain ⟨z,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp j
  obtain ⟨ch,per⟩ := ((common_iff h _).mp mem).2 a i
  unfold revise; dsimp only; split
  · exact ⟨per,fun p e => (Option.some.inj e).symm⟩
  · exact ⟨per,ch⟩

def selected (d : Dossier) (x : Extension) :=
  revise d x (ReturnToDebtor.view d.packet d.question x.base.hearing x.entry)

theorem selected_mem (h : Admissible d ns v b x) :
    selected d x ∈ (result d x).items :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x.entry,(member h).1,rfl⟩,rfl⟩

theorem selected_origin (h : Admissible d ns v b x) :
    (selected d x).event.source=x.award.source :=
  (unchangedMoney d x _).1.trans (member h).2.1.symm

theorem selectedDecision (h : Admissible d ns v b x) :
    (selected d x).event.elected=some .repeatRegress ∧
    (selected d x).event.decision=decideAt (finish d x) d.question.plan
      (right d x.base x.entry) x.award := by
  have e : (ReturnToDebtor.view d.packet d.question x.base.hearing x.entry).event.source=
      x.award.source := (member h).2.1.symm
  simp only [selected,revise,if_pos e,and_self]

theorem actuals (h : Admissible d ns v b x) :
    x.entry.history.e.claim.debtor=d.terms.original ∧
    x.entry.history.file.creditor=d.terms.creditor ∧
    x.entry.history.file.received=expense d.book x.award.source ∧
    expense d.book x.award.source+(account d (selected d x)).suretyLeft=
      x.entry.history.e.claim.limit := by
  let y := ReturnToDebtor.view d.packet d.question x.base.hearing x.entry
  have m : y ∈ (table d x.base).items := List.mem_map.mpr ⟨x.entry,(member h).1,rfl⟩
  obtain ⟨⟨_,_,db,cr,_⟩,_,rc⟩ := ReimbursementCost.money (baseMoney h) m
  have paid := h.allCosts.2.2.1.2.2.2.2
  rw [(member h).2.1]
  refine ⟨db,cr,rc,?_⟩
  have ms := unchangedMoney d x y
  change expense d.book (Series.origin x.entry)+
    ((revise d x y).expense-(revise d x y).event.paid)=_
  rw [ms.2.1,ms.2.2.2.2.2.2.1]
  change x.entry.history.file.received=expense d.book (Series.origin x.entry) at rc
  rw [←rc,paid.1]
  exact Nat.add_sub_of_le paid.2

theorem title_iff (h : Admissible d ns v b x) (a c n l) :
    (selected d x).event.decision=.due a c n l ↔
      Accrued x.entry.history d.question.plan.trigger x.award n ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d x.award.source+l=n := by
  obtain ⟨db,cr,_⟩ := actuals h
  rw [(selectedDecision h).2,due_iff,RightAt]
  have ok : Enabled (finish d x) d.question.plan (right d x.base x.entry) x.award :=
    h.allCosts.2.2.1
  rw [and_iff_right ok,←db,←cr]
  exact Iff.rfl

theorem filing_iff (h : Admissible d ns v b x) (mode : d.question.plan.trigger=.filing1239)
    (a c n l) : (selected d x).event.decision=.due a c n l ↔
      x.award.amount=n ∧ a=d.terms.original ∧ c=d.terms.creditor ∧ back d x.award.source+l=n := by
  have visible : Visible x.entry.history x.award := by
    have last := (bounds (admission h)).2.2.2
    refine ⟨h.papers.2.1,last.2.2.2.2.2.2.2.2,?_⟩
    intro y e
    have sz := h.size
    cases m : b.measure <;> rw [Measured,m] at sz
    · rw [sz.2.2] at e
      cases e
      exact h.papers.2.2.2.2.1.2.2.2.2.2.2.2.2
    · rcases sz with ⟨_,_,u⟩|⟨_,_,u⟩ <;> rw [u] at e <;> contradiction
  rw [title_iff h,mode,Accrued,if_pos rfl,and_iff_right visible]

theorem receipt_iff (h : Admissible d ns v b x) (mode : d.question.plan.trigger=.receipt1238)
    (a c n l) : (selected d x).event.decision=.due a c n l ↔
      (n=x.entry.history.e.claim.limit ∧ 0<expense d.book x.award.source ∧
        expense d.book x.award.source=x.entry.history.e.claim.limit) ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d x.award.source+l=n := by
  rw [title_iff h,mode,Accrued,if_neg (by decide),Cause,←(actuals h).2.2.1]

theorem payout (h : Admissible d ns v b x) {pre post r}
    (pos : d.prior.payouts=pre++r::post) (same : r.source=x.award.source) :
    Target d ns x.base x.entry x.award pre r ∧
    (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r] := by
  have mem : r ∈ d.prior.payouts := by rw [pos];exact List.mem_append_of_mem_right _ (.head _)
  have row := h.allCosts.2.2.2.2.2 pre r post pos
  rw [RowOK,if_pos same] at row
  exact ⟨row,h.frameOK.2.2.2.2.2.1 _ mem⟩

theorem neighbor (h : Admissible d ns v b x) {pre post r}
    (pos : d.prior.payouts=pre++r::post) (diff : r.source≠x.award.source) :
    RowLaw d ns x.base pre r := by
  have row := h.allCosts.2.2.2.2.2 pre r post pos
  rw [RowOK,if_neg diff] at row
  exact row.1




theorem full (h : Admissible d ns v b x) (m : b.measure=.combined)
    (f : d.question.plan.trigger=.filing1239) :
    let n := x.entry.history.e.claim.limit
    x.award.amount=n ∧ back d b.source≤n ∧
    (selected d x).event.decision=.due d.terms.original d.terms.creditor n (n-back d b.source) := by
  obtain ⟨_,_,sum,t⟩ := (combined_iff _ _ _ _ m).mp (admission h)
  have val : x.award.amount=x.entry.history.e.claim.limit := by rw [t];exact sum
  have le : back d x.award.source≤x.award.amount := by
    rcases h.allCosts.2.2.2.1 with z|⟨j,g,ok⟩
    · rw [z]; exact Nat.zero_le _
    · rw [Accrued,if_pos f] at g; rw [g.2]; exact ok
  rw [val,(member h).2.2] at le
  refine ⟨val,le,(filing_iff h f ..).mpr ⟨val,rfl,rfl,?_⟩⟩
  rw [(member h).2.2]; exact Nat.add_sub_of_le le

theorem noPair (d ns b v) (few : (onSource d b.source).length<2) :
    (run d ns (.paired b) v).answers=[] := by
  have none : choices d ns v b=[] := by
    cases e : choices d ns v b with
    | nil => rfl
    | cons y ys =>
      have m : y ∈ choices d ns v b := by rw [e];exact .head _
      have pair := ((choices_iff ..).mp m).papers.2.2.2.2.2.2.1
      rcases pair with p|p <;> simp [p] at few
  simp [run,none]

theorem sameSource (h : Admissible d ns v b x) :
    Inbox.Only.Unique (result d x) x.award.source (selected d x) := by
  let y := ReturnToDebtor.view d.packet d.question x.base.hearing x.entry
  have m : y ∈ (table d x.base).items := List.mem_map.mpr ⟨x.entry,(member h).1,rfl⟩
  have uq := (ReimbursementCost.money (baseMoney h) m).1.1
  have eq : y.event.source=x.award.source := (member h).2.1.symm
  rw [eq] at uq
  have k (ys : List Item) :
      (ys.map (revise d x)).filter (fun u => u.event.source==x.award.source)=
        (ys.filter (fun u => u.event.source==x.award.source)).map (revise d x) := by
    induction ys with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map,List.filter,(unchangedMoney d x e).1,ih]
      split <;> rfl
  apply (Inbox.Only.only_iff ..).mp
  exact (k _).trans (congrArg (List.map (revise d x)) ((Inbox.Only.only_iff ..).mpr uq))

theorem only_iff (h : Admissible d ns v b x) (rule : Inbox.Only.Rule)
    (p : Inbox.Only.Part) (id : p.origin=x.award.source) (l : Nat) :
    Inbox.Only.ask rule (result d x) p=.includePart l ↔
      p.what=.restitution ∧ p.fromDebtor=d.terms.original ∧ p.against=d.terms.creditor ∧
      0<p.amount ∧ ∃ n, Accrued x.entry.history d.question.plan.trigger x.award n ∧
        back d x.award.source+(p.amount+l)=n := by
  have uq := sameSource h
  obtain ⟨_,_,_,_,db,cr,_⟩ := money h (selected_mem h)
  rw [Inbox.Only.permit]
  constructor
  · rintro ⟨z,a,c,n,u,g,kind,i,j,e,pos,rfl⟩
    rw [id,←Inbox.Only.only_iff,(Inbox.Only.only_iff ..).mpr uq] at g
    cases g
    obtain ⟨m,_,_,bal⟩ := (title_iff h ..).mp e
    exact ⟨kind,i.trans db,j.trans cr,pos,n,m,bal⟩
  · rintro ⟨kind,i,j,pos,n,m,bal⟩
    exact ⟨selected d x,_,_,n,p.amount+l,id.symm ▸ uq,kind,i.trans db.symm,j.trans cr.symm,
      (title_iff h ..).mpr ⟨m,rfl,rfl,bal⟩,pos,rfl⟩

theorem noDouble (h : Admissible d ns v b x) {rule ps}
    (yes : Inbox.Only.together rule (result d x) ps=true)
    {p : Inbox.Only.Part} (m : p ∈ ps) (id : p.origin=x.award.source) :
    let spent := back d x.award.source + Inbox.Only.total x.award.source ps
    spent≤x.entry.history.e.claim.limit ∧
    (d.question.plan.trigger=.filing1239 → spent≤x.award.amount) ∧
    (d.question.plan.trigger=.proportional → spent≤expense d.book x.award.source) := by
  obtain ⟨_,l,k⟩ := (Inbox.Only.marked ..).mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp yes).2 p m)
  obtain ⟨_,_,_,_,n,g,eq⟩ :=
    (only_iff h rule {p with amount:=Inbox.Only.total p.origin ps} id l).mp k
  change back d x.award.source+(Inbox.Only.total p.origin ps+l)=n at eq
  rw [id,←Nat.add_assoc] at eq
  have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq)
  have u : RightAt x.entry.history d.question.plan (right d x.base x.entry) x.award
      x.entry.history.e.claim.debtor x.entry.history.file.creditor n n := by
    have z : x.entry.history.returned=0 :=
      (ReimbursementCost.money (baseMoney h)
        (show ReturnToDebtor.view d.packet d.question x.base.hearing x.entry ∈ (table d x.base).items
        from List.mem_map.mpr ⟨_,(member h).1,rfl⟩)).1.2.2.2.2.2.2.2.2
    exact ⟨h.allCosts.2.2.1,g,rfl,rfl,by rw [z,Nat.zero_add]⟩
  have k := threshold u (bounds (admission h)).2.2.1
  refine ⟨Nat.le_trans le k.1,fun f => ?_,fun f => ?_⟩
  · rw [Accrued,if_pos f] at g; rw [g.2]; exact le
  · rw [←(actuals h).2.2.1]; exact Nat.le_trans le (k.2.1 (.inr (.inr f)))




theorem published_iff (d ns b v y a c n l) :
    (y ∈ (run d ns (.paired b) v).answers ∧
      ∃ z, Inbox.Only.Unique y b.source z ∧ z.event.decision=.due a c n l) ↔
    ∃ x, Admissible d ns v b x ∧ result d x=y ∧
      Accrued x.entry.history d.question.plan.trigger x.award n ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d b.source+l=n := by
  rw [paired_iff]
  constructor
  · rintro ⟨⟨u,h,rfl⟩,z,uq,e⟩
    rw [←(member h).2.2,←Inbox.Only.only_iff,(Inbox.Only.only_iff ..).mpr (sameSource h)] at uq
    cases uq
    rw [←(member h).2.2]
    exact ⟨u,h,rfl,(title_iff h ..).mp e⟩
  · rintro ⟨u,h,rfl,m,i,j,eq⟩
    rw [←(member h).2.2] at eq ⊢
    exact ⟨⟨u,h,rfl⟩,_,sameSource h,(title_iff h ..).mpr ⟨m,i,j,eq⟩⟩


theorem noPrepayment (h : Admissible d ns v b x) (m : b.measure=.combined)
    {r} (j : r ∈ d.book.rows) (same : r.wire.source=b.source) :
    (stampOf b.first).earlier r.time=true := by
  have k := ((combined_iff _ _ _ _ m).mp (admission h)).2.1
  exact h.papers.2.2.2.2.2.2.2 m k r j same



theorem fixedAward (h : Admissible d ns v b x) {y} (k : Admissible d ns v b y) :
    x.award=y.award := by
  have same : Measured b x.entry.history.e.claim.limit y.award := by
    have sz := k.size
    cases e : b.measure <;> rw [Measured,e] at sz ⊢
    · have g := h.size
      rw [Measured,e] at g
      exact ⟨sz.1,g.2.1,sz.2.2⟩
    · exact sz
  exact Finding.admitted.inj ((admission h).symm.trans ((diagnose_iff ..).mpr ⟨h.papers,same⟩))

end Dogma.Repeat.ReturnBeforeExpense.PaperTotal
