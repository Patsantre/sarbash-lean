import Dogma.GiftProposal



set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Dogma.Repeat.GiftProposal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open ReturnBeforeExpense (Cash Note journal table back Version versions basis right)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.TwoReturns (main priorMarks)
open GiftLedger.Separated

structure Case where
  input : GiftLedger.Separated.Input
  facts : GiftLedger.Facts


  paper : Option Nat := none

def Case.routed (c : Case) := plan c.input c.facts
def Case.d (c : Case) := c.routed.file
def Case.request (c : Case) := main c.d



def check (c : Case) :=
  Gross.test c.input.file c.facts && GiftTiming.screen c.d c.facts &&
    ReturnBeforeExpense.apartFromTime c.d &&
    c.d.book.rows.all (ReimbursementCost.own c.d.book) &&
    c.routed.notes.all (fun n => decide (n.row ∈ c.d.prior.payouts)) &&
    references c.routed

structure Facts (c : Case) : Prop where
  original : Gross.Full c.input.file c.facts
  role : GiftTiming.Full c.d c.facts
  time : ReturnBeforeExpense.apartFromTime c.d=true
  owner : ∀ r ∈ c.d.book.rows, ReimbursementCost.own c.d.book r=true
  notes : ∀ n ∈ c.routed.notes, n.row ∈ c.d.prior.payouts
  links : References c.routed

theorem check_iff (c) : check c=true ↔ Facts c := by
  simp only [check,Bool.and_eq_true,Gross.test_iff,GiftTiming.screen_iff,List.all_eq_true,
    decide_eq_true_eq,references_iff,and_assoc]
  exact ⟨fun ⟨a,b,d,e,f,g⟩ => ⟨a,b,d,e,f,g⟩,fun h =>
    ⟨h.original,h.role,h.time,h.owner,h.notes,h.links⟩⟩

open ReturnBeforeExpense.PaperTotal (focus onSource indexed Indexed unit fits Fits)



def byPaper (c : Case) (w : Version) (k : Nat) (x : Document) :=
  let j := x.filing.source
  let t := unit j x
  (focus w j).bind fun a =>
    if c.routed.form == .single && x.key == k &&
      decide (onSource c.d j=[x]) && decide (focus w j=[a]) &&
      indexed c.d a.history x && a.history.e.act == .yes &&
      fits c.d c.routed.notes w a t then [Variant.paired ⟨w,a,t⟩] else []

def outcomes (c : Case) (w : Version) :=
  match c.paper with
  | none => forms c.routed w
  | some k => c.d.prior.documents.bind (byPaper c w k)

def Measure (c : Case) (v : Variant) : Prop :=
  match c.paper with
  | none => Form c.routed v
  | some k =>
    ∃ x ∈ c.d.prior.documents, ∃ a, let j := x.filing.source
      c.routed.form=.single ∧ x.key=k ∧ onSource c.d j=[x] ∧ focus v.base j=[a] ∧
      Indexed c.d a.history x ∧ a.history.e.act=.yes ∧
      Fits c.d c.routed.notes v.base a (unit j x) ∧ v=.paired ⟨v.base,a,unit j x⟩

theorem outcomes_iff (c w v) : v ∈ outcomes c w ↔ v.base=w ∧ Measure c v := by
  unfold outcomes Measure
  cases c.paper with
  | none => exact forms_iff ..
  | some k =>
    simp only [Joint.collect,byPaper]
    constructor
    · rintro ⟨x,m,a,_,g⟩
      split at g
      · next y =>
        simp at g
        subst v
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
          ReturnBeforeExpense.PaperTotal.indexed_iff,ReturnBeforeExpense.PaperTotal.fits_iff,
          and_assoc] at y
        exact ⟨rfl,x,m,a,y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2.1,
          y.2.2.2.2.2.1,y.2.2.2.2.2.2,rfl⟩
      · contradiction
    · rintro ⟨rfl,x,m,a,h,k',u,y,p,l,t,e⟩
      refine ⟨x,m,a,by rw [y]; exact .head _,?_⟩
      split
      · rw [← e]; exact .head _
      · next bad =>
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
          ReturnBeforeExpense.PaperTotal.indexed_iff,ReturnBeforeExpense.PaperTotal.fits_iff,and_assoc] at bad
        exact False.elim (bad ⟨h,k',u,y,p,l,t⟩)

def supplement (t : Inbox.Result) (j : EventId) : Option Path :=
  (t.items.find? (fun x => x.event.source==j)).bind (fun x => x.event.elected)

def elected (z : Integrated.Report) (t : Inbox.Result) (j : EventId) :=
  z.answer.choice j <|> supplement t j



def unified (c : Case) (z : Integrated.Report) (t : Inbox.Result) :=
  let route := elected z t
  (t.items.all fun x => x.event.elected == route x.event.source) &&
    (c.d.prior.payouts.all fun r => route r.source == some .repeatRegress) &&
    ((priorMarks c.d).all fun m => route m.source == some .refund) &&
    (c.d.book.rows.all fun p => route p.wire.source == some p.wire.way) &&
    (c.request.base.offers.all fun o => o.path != .repeatRegress ||
      t.items.any fun x => x.event.source==o.source && x.event.elected==some o.path)

def Unified (c : Case) (z : Integrated.Report) (t : Inbox.Result) :=
  let route := elected z t
  (∀ x ∈ t.items, x.event.elected=route x.event.source) ∧
  (∀ r ∈ c.d.prior.payouts, route r.source=some .repeatRegress) ∧
  (∀ m ∈ priorMarks c.d, route m.source=some .refund) ∧
  (∀ p ∈ c.d.book.rows, route p.wire.source=some p.wire.way) ∧
  ∀ o ∈ c.request.base.offers, o.path≠.repeatRegress ∨
    ∃ x ∈ t.items, x.event.source=o.source ∧ x.event.elected=some o.path

theorem unified_iff (c z t) : unified c z t=true ↔ Unified c z t := by
  simp only [unified,Unified,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.any_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

structure Run (c : Case) (z : Integrated.Report) (v : Variant) : Prop where
  facts : Facts c
  opening : Inbox.Accepted c.request c.d.packet c.d.question z
    v.base.duty v.base.letters v.base.hearing v.base.plan
  inventory : Inventory c.d z v.base
  assigned : Authorized c.d z
  form : Measure c v
  same : Unified c z (v.result c.d)

def rows (c : Case) (z : Integrated.Report) :=
  ((versions c.d).filter (inventory c.d z)).bind (outcomes c)

def runs (c : Case) : List (Integrated.Report × Variant) :=
  match Integrated.evaluate c.request strict with
  | .error _ => []
  | .ok z => if check c && authorizeAll c.d z then
      ((rows c z).filter (fun v => unified c z (v.result c.d))).map (Prod.mk z)
    else []

theorem runs_iff (c z v) : (z,v) ∈ runs c ↔ Run c z v := by
  have op := ReturnBeforeExpense.TwoReturns.opening_iff c.d z v.base
  change _ ↔ Integrated.evaluate c.request strict=.ok z ∧ _ at op
  constructor
  · intro m
    unfold runs at m
    split at m
    · contradiction
    · next t e =>
      split at m
      · next y =>
        obtain ⟨u,k,g⟩ := List.mem_map.mp m
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
        obtain ⟨l,b⟩ := List.mem_filter.mp k
        obtain ⟨w,h,j⟩ := Joint.collect.mp l
        obtain ⟨rfl,f⟩ := (outcomes_iff ..).mp j
        obtain ⟨a,d⟩ := List.mem_filter.mp h
        rw [Bool.and_eq_true,check_iff,authorizeAll_iff] at y
        exact ⟨y.1,op.mpr ⟨e,a⟩,(ReturnBeforeExpense.SurplusMap.inventory_iff ..).mp d,y.2,f,(unified_iff ..).mp b⟩
      · contradiction
  · intro h
    obtain ⟨eq,m⟩ := op.mp h.opening
    have p := (Bool.and_eq_true ..).mpr
      ⟨(check_iff ..).mpr h.facts,(authorizeAll_iff ..).mpr h.assigned⟩
    rw [runs,eq]
    simp only [p,if_true]
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨Joint.collect.mpr
      ⟨_,List.mem_filter.mpr ⟨m,(ReturnBeforeExpense.SurplusMap.inventory_iff ..).mpr h.inventory⟩,
      (outcomes_iff ..).mpr ⟨rfl,h.form⟩⟩,(unified_iff ..).mpr h.same⟩,rfl⟩

open ReturnBeforeExpense (post RowLaw Limit Item PaperTotal.Extension)
open ReturnBeforeExpense.PaperTotal (finish RowOK Target)
variable {c : Case} {z : Integrated.Report} {v : Variant}

theorem unchanged (c : Case) :
    c.request.base.offers=c.input.file.prior.base.offers ∧
    c.request.documents=c.input.file.prior.documents ∧
    c.d.prior.payouts=c.input.file.prior.payouts ∧
    c.d.question=c.input.file.question ∧ c.routed.notes=c.input.notes :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Run.strict (g : Run c z v) :
    Integrated.evaluate c.request Integrated.strict=.ok z :=
  ((ReturnBeforeExpense.TwoReturns.opening_iff ..).mp g.opening).1



theorem Facts.basics_iff (f : Facts c) :
    ReturnBeforeExpense.TwoReturns.Basics c.d c.routed.notes ↔
    c.input.file.prior.base.offers=[] := by
  obtain ⟨ok,a,_,_,_,rows,valid⟩ := f.role
  refine ⟨fun g => g.2.2.1,fun e => ⟨ok,f.owner,e,a.1,f.time,?_,rows,f.notes,valid⟩⟩
  intro r mem x j
  have h : r.event ∈ journal c.d := by
    have m : r.event ∈ (journal c.d).filter (fun u => u.id==r.id) := by
      rw [(rows r mem).1]
      exact .head _
    exact (List.mem_filter.mp m).1
  obtain ⟨u,w⟩ := a.2.2 x j r.event h
  exact ⟨Ne.symm u,Ne.symm w⟩

theorem Run.legacy_iff (g : Run c z v) (standard : c.paper=none) :
    Valid c.routed z v ↔ c.input.file.prior.base.offers=[] := by
  have f := g.form
  rw [Measure,standard] at f
  exact ⟨fun a => g.facts.basics_iff.mp a.basics,fun h =>
    ⟨g.facts.links,g.facts.basics_iff.mpr h,g.opening,g.inventory,g.assigned,f⟩⟩

theorem Run.directChoice (g : Run c z v) {χ} (u : Agreement c.request z χ)
    (personal : Direct c.input.file) {y} (r : Integrated.Recorded (actual c.input.file) y) :
    y.answer=z.answer ∧ Agreement (actual c.input.file) y χ := by
  obtain ⟨p,q⟩ := withoutProjection personal c.facts
  have d : c.d=c.input.file := p
  apply u.attach (Integrated.graph.mp g.strict).1 _ r
  rw [Case.request,main,d,(ReturnBeforeExpense.intact _).2.1,q]


theorem Run.oneChoice (g : Run c z v) :
    ∃ π χ, PlanCheck.Compatible z.answer π ∧ PlanCheck.Across c.request.input z.answer π ∧
      Agreement c.request z χ ∧
      (∀ x ∈ (v.result c.d).items, x.event.elected=χ x.event.source .excess) ∧
      (∀ m ∈ priorMarks c.input.file, χ m.source .excess=some .refund) ∧
      (∀ r ∈ c.input.file.prior.payouts, χ r.source .excess=some .repeatRegress) ∧
      (∀ p ∈ c.d.book.rows, χ p.wire.source .excess=some p.wire.way) ∧
      ∀ j, ProposalCheck.Offer.mk j .excess .repeatRegress ∈ c.input.file.prior.base.offers →
        ∃ x ∈ (v.result c.d).items, x.event.source=j ∧ x.event.elected=some .repeatRegress := by
  obtain ⟨π,l,u⟩ := (strictFacts g.strict).2.2.2
  obtain ⟨eq,r,m,b,o⟩ := g.same
  exact ⟨π,_,l,u,agreement g.strict l (supplement (v.result c.d)),eq,m,r,b,
    fun j t => (o ⟨j,.excess,.repeatRegress⟩ t).resolve_left (fun ne => ne rfl)⟩

theorem Run.account (g : Run c z v) (j : Nat) :
    (ReturnBeforeExpense.SurplusMap.balance c.d z j).refunded + (ReturnBeforeExpense.SurplusMap.balance c.d z j).remaining =
      (ReturnBeforeExpense.SurplusMap.balance c.d z j).surplus := by
  obtain ⟨r,p,_⟩ := strictFacts g.strict
  exact Inbox.Bases.Separate.identity (v:=.separate) (k:=.certified) ⟨r,p⟩ j

theorem Run.own_iff (g : Run c z v) (j n m r : Nat) :
    Balance.mk j n m r ∈ balances c.d z ↔ ∃ l, Source c.d z l ∧ l.event.id=j ∧
      n=l.excess ∧ m=Inbox.Bases.Separate.cash c.request j .refund ∧ m+r=n := by
  have cap (l) (p : Source c.d z l) : l.excess=capacity z.answer.principal l.event.id :=
    (g.inventory.2.2.2.2.1 l p).2.2.2.2.1
  rw [balances,List.mem_map]
  constructor
  · rintro ⟨k,h,e⟩
    obtain ⟨l,t,rfl⟩ := (ReturnBeforeExpense.SurplusMap.listed_iff ..).mp h
    cases e
    exact ⟨_,t,rfl,(cap l t).symm,rfl,g.account _⟩
  · rintro ⟨l,t,rfl,rfl,rfl,a⟩
    refine ⟨_,(ReturnBeforeExpense.SurplusMap.listed_iff ..).mpr ⟨l,t,rfl⟩,?_⟩
    rw [cap l t] at a ⊢
    have eq := Nat.add_left_cancel ((g.account l.event.id).trans a.symm)
    rw [←eq]
    rfl

def Terms (d : Dossier) (ns : List Note) : Variant → Prop
  | .ordinary w => Regular d ns w
  | .paired x => focus x.base x.award.source=[x.entry] ∧
      x.award.amount ≤ x.entry.history.e.claim.limit ∧ Fits d ns x.base x.entry x.award

theorem Run.terms (g : Run c z v) : Terms c.d c.routed.notes v := by
  have h := g.form
  unfold Measure at h
  split at h
  · cases v with
    | ordinary w => exact h.2
    | paired x =>
      obtain ⟨b,_,k,p,q,r⟩ := h
      have bound := ReturnBeforeExpense.PaperTotal.bounds
        ((ReturnBeforeExpense.PaperTotal.diagnose_iff ..).mpr ⟨p,q⟩)
      have e := bound.1.trans p.1.symm
      simp only [Terms,e]
      exact ⟨k,bound.2.2.1,r⟩
  · obtain ⟨x,_,a,_,_,_,f,u,_,s,b⟩ := h
    rw [b]
    exact ⟨f,u.2.2.2.2.2.1,s⟩

theorem Run.reconciled (g : Run c z v) :
    ReimbursementCost.Reconciled (basis c.d) v.base.duty (table c.d v.base) := by
  cases v with
  | ordinary => exact g.terms.1
  | paired => exact g.terms.2.2.1

theorem Run.every (g : Run c z v) {pre tail : List Cash} {r : Cash}
    (cut : c.input.file.prior.payouts=pre++r::tail) :
    (journal c.input.file).filter (fun e => e.id==r.id)=[r.event] ∧
    (∀ m ∈ priorMarks c.input.file, r.id≠m.payment ∧ r.source≠m.source) ∧
    (RowLaw c.d c.routed.notes v.base pre r ∨
      ∃ x, v=.paired x ∧ r.source=x.award.source ∧
        Target c.d c.routed.notes x.base x.entry x.award pre r) := by
  have mem : r ∈ c.input.file.prior.payouts := by
    rw [cut]; exact List.mem_append_of_mem_right _ (.head _)
  refine ⟨(g.facts.original.2.2.2.2.2.1 _ mem).1,?_,?_⟩
  · intro m jm
    obtain ⟨id,_,rows,_⟩ := g.inventory.2.2.2.2.2.2 m jm
    obtain ⟨l,src,e⟩ := (ReturnBeforeExpense.SurplusMap.listed_iff ..).mp id
    exact ⟨rows r mem, e ▸ (g.inventory.2.2.2.2.1 l src).2.2.2.2.2.2.2.1 r mem⟩
  · cases v with
    | ordinary w => exact .inl (g.terms.2.1 pre r tail cut)
    | paired x =>
      have h := g.terms.2.2.2.2.2.2.2 pre r tail cut
      unfold RowOK at h
      split at h
      · exact .inr ⟨_,rfl,by assumption,h⟩
      · exact .inl h.1

theorem Run.money (g : Run c z v) {x} (m : x ∈ (v.result c.d).items) :
    x.event.received=expense c.input.file.book x.event.source ∧
    x.event.regained=back c.input.file x.event.source ∧
    x.event.used=ReimbursementCost.marks c.d x.event.source ∧
    x.debtor=c.d.terms.original ∧ x.creditor=c.d.terms.creditor ∧
    (∃ e ∈ c.d.events, e.id=x.event.source ∧ e.debt=c.d.terms.debt ∧
      0<ReimbursementCost.face c.d.terms e ∧ ReimbursementCost.face c.d.terms e=x.expense) ∧
    x.event.source ∉ ids c.d z := by
  obtain ⟨y,j,s,p,b,u,d,k,a⟩ : ∃ y ∈ (table c.d v.base).items,
      x.event.source=y.event.source ∧ x.event.received=y.event.received ∧
      x.event.regained=back c.d y.event.source ∧ x.event.used=y.event.used ∧
      x.debtor=y.debtor ∧ x.creditor=y.creditor ∧ x.expense=y.expense := by
    cases v with
    | ordinary w =>
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
      exact ⟨y,j,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | paired t =>
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
      obtain ⟨s,_,p,b,u,_,a,_,d,k⟩ := ReturnBeforeExpense.PaperTotal.unchangedMoney c.d t y
      exact ⟨y,j,s,p,b,u,d,k,a⟩
  rw [s,p,b,u,d,k,a]
  obtain ⟨_,src,deb,cr,used,_,paid,_⟩ := g.reconciled.2.2.2.1 y j
  refine ⟨paid.trans (Gross.counts g.facts.original _).1,rfl,used,deb,cr,src,?_⟩
  intro other
  obtain ⟨l,src,eq⟩ := (ReturnBeforeExpense.SurplusMap.listed_iff ..).mp other
  exact (g.inventory.2.2.2.2.1 l src).2.2.2.2.2.1 y j eq.symm

end Dogma.Repeat.GiftProposal
