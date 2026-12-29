import Dogma.PaperTotalPlan





set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace Dogma.Repeat.ReturnBeforeExpense.Installments
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense debitOf countBy)
open PaperTotal (Numbering Pairing Award Extension target Target Indexed Admissible decideAt
  Enabled Visible Accrued Checked selected finish)

inductive Scope where
  | notice
  | portion
  deriving DecidableEq, Repr

def charged (ns : List Note) (l : Link) :=
  (ns.filter (fun x => x.link == l)).foldr (fun x n => x.row.amount+n) 0

def ceiling (d : Dossier) (b : Pairing) : Link → Option Nat
  | .document k => if k=b.first.key then some b.first.filing.amount
    else if k=b.second.key then some b.second.filing.amount else none
  | .receipt k =>
    match d.book.rows.filter (fun x => x.wire.id==k && x.wire.source==b.source &&
        x.wire.way==.repeatRegress) with
    | [x] => some (debitOf d.book x)
    | _ => none

def budgets (d : Dossier) (b : Pairing) (ns : List Note) (s : Scope) :=
  s==.notice || ns.all fun x => (ceiling d b x.link).any fun n => decide (charged ns x.link ≤ n)

def Budgets (d : Dossier) (b : Pairing) (ns : List Note) (s : Scope) :=
  s=.notice ∨ ∀ x ∈ ns, ∃ n, ceiling d b x.link=some n ∧ charged ns x.link ≤ n

theorem budgets_iff (d b ns s) : budgets d b ns s=true ↔ Budgets d b ns s := by
  simp only [budgets,Budgets,Bool.or_eq_true,beq_iff_eq,List.all_eq_true]
  apply or_congr_right
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  cases ceiling d b x.link <;> simp [Option.any]

theorem capacity {d b ns} (ok : Budgets d b ns .portion) {x} (r : x ∈ ns) :
    ∃ n, ceiling d b x.link=some n ∧ charged ns x.link ≤ n :=
  (ok.resolve_left (by decide)) _ r

def phase (b : Pairing) (r : Cash) :=
  if (stampOf b.second).earlier (atEvent r.event)
  then PaperTotal.both b else PaperTotal.unit b.source b.first

def Size (b : Pairing) (r : Cash) (a : Award) :=
  ((stampOf b.second).earlier (atEvent r.event)=true ∧ a=PaperTotal.both b) ∨
  ((stampOf b.second).earlier (atEvent r.event)≠true ∧ a=PaperTotal.unit b.source b.first)

theorem phase_iff (b r t) : phase b r=t ↔ Size b r t := by
  unfold phase Size
  split <;> rename_i h <;> simp [h,eq_comm]




def references (d : Dossier) (ns : List Note) (b : Pairing) (pre : List Cash) (r : Cash)
    (t : Award) :=
  let a := PaperTotal.unit b.source b.first
  let xs := ns.filter fun x => x.row.id==r.id
  PaperTotal.pin d ns pre r t || PaperTotal.pin d ns pre r a ||
    (decide (old d pre r=none) && xs.any fun x =>
      decide (xs=[x] ∧ x.row=r) && (PaperTotal.points d r t x.link || PaperTotal.points d r a x.link))

def BasisOf (d : Dossier) (ns : List Note) (b : Pairing) (pre : List Cash) (r : Cash)
    (t : Award) :=
  let a := PaperTotal.unit b.source b.first
  let xs := ns.filter fun x => x.row.id==r.id
  PaperTotal.Pin d ns pre r t ∨ PaperTotal.Pin d ns pre r a ∨
    (old d pre r=none ∧ ∃ l, xs=[⟨r,l⟩] ∧
      (PaperTotal.Points d r t l ∨ PaperTotal.Points d r a l))

theorem references_iff (d ns b pre r t) :
    references d ns b pre r t=true ↔ BasisOf d ns b pre r t := by
  simp only [references,BasisOf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,PaperTotal.pin_iff,PaperTotal.points_iff,or_assoc]
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨a,l⟩,_,⟨eq,rfl⟩,ok⟩
    exact ⟨l,eq,ok⟩
  · rintro ⟨l,eq,ok⟩
    exact ⟨⟨r,l⟩,by rw [eq]; simp,⟨eq,rfl⟩,ok⟩

def verifies (d : Dossier) (ns : List Note) (b : Pairing) (x : Extension)
    (a : Award) (pre : List Cash) (r : Cash) :=
  let h := atRow x.entry.history pre r
  let o := opening d pre h
  references d ns b pre r a && matchesCost (old d pre r) (priorExpense d r) &&
    h.file.received==priorExpense d r &&
    Pathway.named o d.packet.asOf (Pathway.initial o) (step r) &&
    PaperTotal.enough r (decideAt h d.question.plan (right d x.base x.entry) a)

def Verified (d : Dossier) (ns : List Note) (b : Pairing) (x : Extension)
    (a : Award) (pre : List Cash) (r : Cash) :=
  let h := atRow x.entry.history pre r
  let o := opening d pre h
  BasisOf d ns b pre r a ∧ matchesCost (old d pre r) (priorExpense d r)=true ∧
    h.file.received=priorExpense d r ∧
    Pathway.Identified o d.packet.asOf (Pathway.initial o) (step r) ∧
    ∃ n l, PaperTotal.RightAt h d.question.plan (right d x.base x.entry) a r.payee r.payer n l ∧
      r.amount≤l

theorem verifies_iff (d ns b x a pre r) :
    verifies d ns b x a pre r=true ↔ Verified d ns b x a pre r := by
  simp only [verifies,Verified,Bool.and_eq_true,beq_iff_eq,references_iff,Pathway.named_iff,
    PaperTotal.enough_iff,PaperTotal.due_iff,and_assoc]

theorem beforeFunds {d ns b x pre r}
    (ok : Verified d ns b x (PaperTotal.unit b.source b.first) pre r)
    (noneYet : old d pre r=some .noReceipt) :
    Target d ns x.base x.entry (PaperTotal.unit b.source b.first) pre r := by
  refine ⟨?_,ok.2⟩
  rcases ok.1 with h|h|⟨h,_⟩
  · exact h
  · exact h
  · rw [noneYet] at h; contradiction

def checkRow (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope) (x : Extension)
    (pre : List Cash) (r : Cash) :=
  let h := atRow x.entry.history pre r
  let a := phase b r
  r.source==b.source && PaperTotal.visible h a &&
    (s==.notice || decide (total b.source pre + r.amount ≤ a.amount)) &&
    verifies d ns b x a pre r

def Row (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope) (x : Extension)
    (pre : List Cash) (r : Cash) :=
  r.source=b.source ∧ ∃ a, Size b r a ∧ Visible (atRow x.entry.history pre r) a ∧
    (s=.notice ∨ total b.source pre + r.amount ≤ a.amount) ∧
    Verified d ns b x a pre r

theorem row_iff (d ns b s x pre r) :
    checkRow d ns b s x pre r=true ↔ Row d ns b s x pre r := by
  simp only [checkRow,Row,← phase_iff,exists_eq_left',Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq,PaperTotal.visible_iff,verifies_iff,and_assoc]

def walk (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope) (x : Extension)
    (pre : List Cash) : List Cash → Bool
  | [] => true
  | r::rs => checkRow d ns b s x pre r && walk d ns b s x (pre++[r]) rs

theorem walk_iff (d ns b s x pre rs) : walk d ns b s x pre rs=true ↔
    ∀ us r vs, rs=us++r::vs → Row d ns b s x (pre++us) r := by
  induction rs generalizing pre with
  | nil =>
    refine ⟨fun _ us r vs e => ?_,fun _ => rfl⟩
    cases us <;> contradiction
  | cons a xs ih =>
    rw [walk,Bool.and_eq_true,row_iff,ih]
    constructor
    · rintro ⟨f,g⟩ (_|⟨y,us⟩) r vs e
      · cases e; simpa using f
      · obtain ⟨rfl,rest⟩ := List.cons.inj e
        simpa [List.append_assoc] using g us r vs rest
    · intro f
      refine ⟨by simpa using f [] a xs rfl,?_⟩
      intro us r vs e
      simpa [List.append_assoc] using f (a::us) r vs (by simp [e])

theorem filed {d ns b s x pre r} (p : Row d ns b s x pre r)
    (earlyB : (stampOf b.second).earlier (atEvent r.event)≠true) :
    Visible (atRow x.entry.history pre r) (PaperTotal.unit b.source b.first) ∧
    (s=.portion → total b.source pre+r.amount≤b.first.filing.amount) ∧
    Verified d ns b x (PaperTotal.unit b.source b.first) pre r := by
  obtain ⟨_,a,l,q,c,g⟩ := p
  have t : a = PaperTotal.unit b.source b.first :=
    (l.resolve_left fun h => earlyB h.1).2
  subst a
  exact ⟨q,by rintro rfl; exact c.resolve_left (by decide),g⟩

end Dogma.Repeat.ReturnBeforeExpense.Installments
