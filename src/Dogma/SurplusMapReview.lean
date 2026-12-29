import Dogma.SurplusMap
import Dogma.PaperTotalPlan
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)


structure Request where
  file : Dossier
  notes : List Note := []
  mode : Interpretation := .settled
  form : PaperTotal.Mode := .single

def numbering : Interpretation → PaperTotal.Numbering
  | .reserved => .reservedKey
  | .settled => .actualClosing


inductive Variant where
  | ordinary (w : Version)
  | paired (x : PaperTotal.Extension)

def Variant.base : Variant → Version
  | .ordinary w => w
  | .paired x => x.base

def Variant.result (d : Dossier) : Variant → Inbox.Result
  | .ordinary w => settled d w
  | .paired x => PaperTotal.result d x

def forms (i : Request) (w : Version) :=
  match i.form with
  | .single => if eligiblePlan i.file i.notes w then [Variant.ordinary w] else []
  | .paired b => (PaperTotal.attempt i.file i.notes b w).map Variant.paired

def Regular (d : Dossier) (ns : List Note) (w : Version) :=
  ReimbursementCost.Reconciled (basis d) w.duty (table d w) ∧
  (∀ pre r post, d.prior.payouts=pre++r::post → RowLaw d ns w pre r) ∧
  ∀ x ∈ (table d w).items, Limit d x

def Form (i : Request) : Variant → Prop
  | .ordinary w => i.form=.single ∧ Regular i.file i.notes w
  | .paired x => ∃ b, i.form=.paired b ∧ PaperTotal.focus x.base b.source=[x.entry] ∧
    PaperTotal.Checked i.file x.entry.history b ∧
    PaperTotal.Measured b x.entry.history.e.claim.limit x.award ∧
    PaperTotal.Fits i.file i.notes x.base x.entry x.award

theorem regular_iff (d ns w) : eligiblePlan d ns w=true ↔ Regular d ns w := by
  simp only [eligiblePlan,Regular,Bool.and_eq_true,ReimbursementCost.reconcile_iff,
    every_iff,List.nil_append,and_assoc]
  simp only [List.all_eq_true,within_iff]

theorem forms_iff (i w v) : v ∈ forms i w ↔ v.base=w ∧ Form i v := by
  cases v with
  | ordinary u =>
    cases h : i.form with
    | single =>
      cases e : eligiblePlan i.file i.notes w <;>
        simp [forms,Form,h,e,Variant.base,←regular_iff] <;>
        intro g <;> subst u <;> simp [e]
    | paired b => simp [forms,Form,h,List.mem_map]
  | paired x =>
    cases h : i.form with
    | single => simp [forms,Form,h]; split <;> simp
    | paired b =>
      simp only [forms,Form,h,Variant.base,List.mem_map,Variant.paired.injEq,
        exists_eq_right,PaperTotal.attempt_iff,PaperTotal.Mode.paired.injEq,exists_eq_left,
        PaperTotal.fits_iff]
      constructor
      · rintro ⟨rfl,h⟩; exact ⟨rfl,_,rfl,h⟩
      · rintro ⟨rfl,_,rfl,h⟩; exact ⟨rfl,h⟩




def outside (d : Dossier) :=
  d.book.other.map ReimbursementCost.Debit.id ++ d.book.papers.map ReimbursementCost.Paper.id

def keys (d : Dossier) :=
  (journal d).map Life.Event.id ++ d.prior.documents.map Integrated.Document.key ++ outside d

def externalOK (d : Dossier) :=
  distinct (fun j => j) (keys d) &&
  (d.prior.payouts.all fun r => decide (r.settledBy ∉ outside d)) &&
  (d.book.other.all fun r => r.time.through d.packet.asOf) &&
  (d.book.papers.all fun p => p.issued.through d.packet.asOf) &&
  (d.book.lots.all fun l => l.available.through d.packet.asOf)

def External (d : Dossier) :=
  Unique (fun j => j) (keys d) ∧
  (∀ r ∈ d.prior.payouts, r.settledBy ∉ outside d) ∧
  (∀ r ∈ d.book.other, r.time.through d.packet.asOf=true) ∧
  (∀ p ∈ d.book.papers, p.issued.through d.packet.asOf=true) ∧
  ∀ l ∈ d.book.lots, l.available.through d.packet.asOf=true

theorem external_iff (d) : externalOK d=true ↔ External d := by
  simp only [externalOK,External,ReimbursementCost.distinct_iff,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def ProperLinks (d : Dossier) (ns : List Note) :=
  (∀ x ∈ ns, PaperTotal.kind d.question.plan.trigger x.link=true) ∧ External d

def references (i : Request) :=
  TwoReturns.references i.mode i.file && (PaperTotal.numbers i.file (numbering i.mode) &&
    ((i.notes.all fun x => PaperTotal.kind i.file.question.plan.trigger x.link) && externalOK i.file))

def References (i : Request) :=
  TwoReturns.Bound i.mode i.file ∧ PaperTotal.Numbers i.file (numbering i.mode) ∧
  ProperLinks i.file i.notes

theorem references_iff (i) : references i=true ↔ References i := by
  simp only [references,References,Bool.and_eq_true,TwoReturns.references_iff,PaperTotal.numbers_iff,
    ProperLinks,List.all_eq_true,external_iff]



def candidates (i : Request) : List (Integrated.Report × Variant) :=
  let d := i.file
  match Integrated.evaluate (main d) strict with
  | .error _ => []
  | .ok z =>
    if references i && TwoReturns.basics d i.notes && authorizeAll d z then
      (((versions d).filter (inventory d z)).bind (forms i)).map (Prod.mk z)
    else []

structure Valid (i : Request) (z : Integrated.Report) (v : Variant) : Prop where
  references : References i
  basics : TwoReturns.Basics i.file i.notes
  opening : Inbox.Accepted (main i.file) i.file.packet i.file.question z
    v.base.duty v.base.letters v.base.hearing v.base.plan
  sources : Inventory i.file z v.base
  assigned : Authorized i.file z
  entire : Form i v

theorem candidates_iff (i z v) : (z,v) ∈ candidates i ↔ Valid i z v := by
  constructor
  · intro mem
    unfold candidates at mem
    dsimp only at mem
    split at mem
    · contradiction
    · next t e =>
      split at mem
      · next yes =>
        obtain ⟨u,g,eq⟩ := List.mem_map.mp mem
        cases eq
        obtain ⟨w,k,f⟩ := Joint.collect.mp g
        obtain ⟨rfl,q⟩ := (forms_iff ..).mp f
        obtain ⟨a,b⟩ := List.mem_filter.mp k
        simp only [Bool.and_eq_true,references_iff,TwoReturns.basics_iff,authorizeAll_iff] at yes
        exact ⟨yes.1.1,yes.1.2,(TwoReturns.opening_iff ..).mpr ⟨e,a⟩,
          (inventory_iff ..).mp b,yes.2,q⟩
      · contradiction
  · intro h
    obtain ⟨e,a⟩ := (TwoReturns.opening_iff ..).mp h.opening
    have yes : references i && TwoReturns.basics i.file i.notes && authorizeAll i.file z := by
      simp only [Bool.and_eq_true,references_iff,TwoReturns.basics_iff,authorizeAll_iff]
      exact ⟨⟨h.references,h.basics⟩,h.assigned⟩
    simp only [candidates,e,if_pos yes]
    exact List.mem_map.mpr ⟨v,Joint.collect.mpr ⟨v.base,
      List.mem_filter.mpr ⟨a,(inventory_iff ..).mpr h.sources⟩,(forms_iff ..).mpr ⟨rfl,h.entire⟩⟩,rfl⟩

structure Balance where
  source : EventId
  surplus : Nat
  refunded : Nat
  remaining : Nat
  deriving Repr, DecidableEq

def balance (d : Dossier) (z : Integrated.Report) (j : EventId) : Balance :=
  ⟨j,capacity z.answer.principal j,Separate.cash (main d) j .refund,
    Separate.remainder (main d) z j⟩

def balances (d : Dossier) (z : Integrated.Report) := (ids d z).map (balance d z)

structure Answer where
  own : List Balance
  result : Inbox.Result
  byDischarge : TwoReturns.Answer

def Answer.entries (a : Answer) := a.byDischarge.entries



def display (d : Dossier) (z : Integrated.Report) (v : Variant) : Answer :=
  let t := v.result d
  ⟨balances d z,t,{TwoReturns.accountAt d z v.base with entries:=t.items.map (account d)}⟩

structure Reply where
  request : Request
  previous : TwoReturns.Reply
  checked : Except Integrated.Error Integrated.Report
  role : Except Integrated.Error Integrated.Report
  plans : List (Integrated.Report × Variant)
  conditional : List Answer
  strictAnswers : List Answer


def inspect (i : Request) : Reply :=
  let d := i.file
  let old := TwoReturns.inspect d i.notes i.mode
  let raw := Integrated.evaluate (actual d) strict
  let xs := candidates i
  let ys := xs.map fun p => display d p.1 p.2
  ⟨i,old,raw,diagnosis d,xs,ys,match raw with | .ok _ => ys | .error _ => []⟩

theorem retained (i) :
    (inspect i).request=i ∧
    (inspect i).previous=TwoReturns.inspect i.file i.notes i.mode ∧
    (inspect i).previous.previous.index=i.notes ∧
    (inspect i).previous.events=journal i.file ∧
    (inspect i).previous.originals=priorMarks i.file ∧
    (inspect i).checked=Integrated.evaluate (actual i.file) strict ∧
    (inspect i).role=Integrated.evaluate (comparison i.file) strict ∧
    (actual i.file).documents=i.file.prior.documents ∧
    (main i.file).documents=i.file.prior.documents ∧
    (actual i.file).payouts=i.file.prior.payouts ∧
    (actual i.file).input.story.raw.events=i.file.events ++ i.file.book.rows.map ReimbursementCost.Payment.actual := by
  repeat' first | apply And.intro | rfl

theorem conditional_iff (i a) : a ∈ (inspect i).conditional ↔
    ∃ z v, Valid i z v ∧ display i.file z v=a := by
  change a ∈ ((candidates i).map fun p => display i.file p.1 p.2) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨z,v⟩,g,rfl⟩; exact ⟨z,v,(candidates_iff ..).mp g,rfl⟩
  · rintro ⟨z,v,g,rfl⟩; exact ⟨(z,v),(candidates_iff ..).mpr g,rfl⟩

theorem strict_iff (i a) : a ∈ (inspect i).strictAnswers ↔
    (∃ y, Integrated.Recorded (actual i.file) y ∧ y.passes strict=true) ∧
    ∃ z v, Valid i z v ∧ display i.file z v=a := by
  rw [←conditional_iff]
  simp only [←Integrated.graph]
  cases e : Integrated.evaluate (actual i.file) strict <;> simp [inspect,e]

theorem noBypass {i err} (bad : Integrated.evaluate (actual i.file) strict=.error err) :
    (inspect i).checked=.error err ∧ (inspect i).strictAnswers=[] := by
  simp [inspect,bad]



theorem overlap_iff (d ns m z w) :
    (z,Variant.ordinary w) ∈ candidates ⟨d,ns,m,.single⟩ ∧ SingleOrigin d ↔
    (z,w) ∈ (TwoReturns.inspect d ns m).candidates ∧ Inventory d z w ∧
    PaperTotal.Numbers d (numbering m) ∧ ProperLinks d ns := by
  rw [candidates_iff,TwoReturns.proof_iff]
  constructor
  · rintro ⟨h,s⟩
    have g : Regular d ns w := h.entire.2
    exact ⟨⟨h.references.1,h.basics,h.opening,(commonMarks h.sources).mpr ⟨s,h.assigned⟩,g⟩,
      h.sources,h.references.2⟩
  · rintro ⟨⟨n,b,o,r,g⟩,inv,keys⟩
    obtain ⟨s,p⟩ := (commonMarks inv).mp r
    exact ⟨⟨⟨n,keys⟩,b,o,inv,p,⟨rfl,g⟩⟩,s⟩

theorem former_iff (d ns m y) (one : SingleOrigin d)
    (shared : ∀ z w, (z,w) ∈ (TwoReturns.inspect d ns m).candidates →
      Inventory d z w ∧ PaperTotal.Numbers d (numbering m) ∧ ProperLinks d ns) :
    (∃ a ∈ (inspect ⟨d,ns,m,.single⟩).conditional, a.byDischarge=y) ↔
      y ∈ (TwoReturns.inspect d ns m).answers := by
  constructor
  · rintro ⟨a,u,rfl⟩
    obtain ⟨z,v,g,rfl⟩ := (conditional_iff ..).mp u
    cases v with
    | ordinary w =>
      have k := ((overlap_iff ..).mp ⟨(candidates_iff ..).mpr g,one⟩).1
      exact List.mem_map.mpr ⟨(z,w),k,rfl⟩
    | paired x => obtain ⟨_,bad,_⟩ := g.entire; contradiction
  · intro u
    obtain ⟨b,z,w,h,rfl⟩ := (TwoReturns.inspect_iff ..).mp u
    have k := (TwoReturns.proof_iff ..).mpr ⟨b,h⟩
    have p := ((overlap_iff ..).mpr ⟨k,shared z w k⟩).1
    exact ⟨_,(conditional_iff ..).mpr ⟨z,_,(candidates_iff ..).mp p,rfl⟩,rfl⟩

theorem oldImpossible {d : Dossier} {r : Model.Recourse} (m : r ∈ priorMarks d)
    (diff : r.source≠d.question.discharge) (ns v) :
    (TwoReturns.inspect d ns v).answers=[] := by
  cases e : (TwoReturns.inspect d ns v).answers with
  | nil => rfl
  | cons y ys =>
    have j : y ∈ (TwoReturns.inspect d ns v).answers := by rw [e]; exact .head _
    obtain ⟨_,_,_,g,_⟩ := (TwoReturns.inspect_iff ..).mp j
    exact False.elim (diff (g.2.2.1 r m).1.1)



theorem pairedOverlap (d ns m b x) (empty : priorMarks d=[]) :
    (∃ z, (z,Variant.paired x) ∈ candidates ⟨d,ns,m,.paired b⟩) ↔
    PaperTotal.Admissible d ns (numbering m) b x ∧ TwoReturns.Bound m d ∧ ProperLinks d ns ∧
    ∃ z, Integrated.evaluate (main d) strict=.ok z ∧ Inventory d z x.base := by
  simp only [candidates_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨b',e,l,p,q,f⟩ := h.entire
    cases e
    obtain ⟨g,a⟩ := (TwoReturns.opening_iff ..).mp h.opening
    exact ⟨⟨(TwoReturns.previousFrame ..).mpr ⟨empty,h.basics⟩,h.references.2.1,
      (versions_iff ..).mp a,l,p,q,f⟩,h.references.1,h.references.2.2,z,g,h.sources⟩
  · rintro ⟨h,n,t,z,g,r⟩
    exact ⟨z,⟨n,h.numbering,t⟩,((TwoReturns.previousFrame ..).mp h.frameOK).2,
      (TwoReturns.opening_iff ..).mpr ⟨g,(versions_iff ..).mpr h.original⟩,r,
      show Authorized d z by simp [Authorized,empty],
      b,rfl,h.located,h.papers,h.size,h.allCosts⟩

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap
