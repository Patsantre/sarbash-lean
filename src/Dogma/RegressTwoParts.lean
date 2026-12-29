import Dogma.RegressFirstPart



set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace Dogma.Repeat.ReturnBeforeExpense.Installments
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense debitOf countBy)
open PaperTotal (Numbering Pairing Award Extension target Target Indexed Admissible decideAt
  Enabled Visible Accrued Checked selected finish)

def pass (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope)
    (v : Numbering) (x : Extension) :=
  frame d ns && PaperTotal.numbers d v && b.measure==.combined &&
    PaperTotal.checkPair d x.entry.history b && budgets d b ns s &&
    PaperTotal.coversBack d x.entry x.award && walk d ns b s x [] d.prior.payouts

def paths (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope) (v : Numbering) :=
  (PaperTotal.choices (basis d) [] .reservedKey b).filter (pass d ns b s v)

structure Schedule (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope)
    (v : Numbering) (x : Extension) : Prop where
  initial : PaperTotal.Admissible (basis d) [] .reservedKey b x
  allFacts : Frame d ns
  numbers : PaperTotal.Numbers d v
  combined : b.measure=.combined
  forms : Checked d x.entry.history b
  claims : Budgets d b ns s
  covered : PaperTotal.Covered d x.entry x.award
  each : ∀ pre r post, d.prior.payouts=pre++r::post → Row d ns b s x pre r

theorem paths_iff (d ns b s v x) :
    x ∈ paths d ns b s v ↔ Schedule d ns b s v x := by
  simp only [paths,pass,List.mem_filter,PaperTotal.choices_iff,Bool.and_eq_true,
    frame_iff,PaperTotal.numbers_iff,beq_iff_eq,PaperTotal.pair_iff,budgets_iff,
    PaperTotal.covered_iff,walk_iff,List.nil_append,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.initial,h.allFacts,h.numbers,h.combined,h.forms,h.claims,h.covered,h.each⟩⟩

structure Findings where
  prior : PaperTotal.Output
  paths : List Extension
  decisions : List Item
  accounts : List Account

def inspect (d : Dossier) (ns : List Note) (b : Pairing) (s : Scope) (v : Numbering) :=
  let ts := paths d ns b s v
  let us := ts.map (selected d)
  Findings.mk (PaperTotal.run d ns (.paired b) v) ts us (us.map (account d))

theorem recorded (d ns b s v) :
    (inspect d ns b s v).prior=PaperTotal.run d ns (.paired b) v ∧
    (inspect d ns b s v).prior.original.events=journal d ∧
    (inspect d ns b s v).prior.original.strictResult=Integrated.evaluate (actual d) strict :=
  ⟨rfl,(PaperTotal.retained d ns (.paired b) v).2⟩

theorem decisions_iff (d ns b s v a) :
    a ∈ (inspect d ns b s v).decisions ↔ ∃ x, Schedule d ns b s v x ∧ selected d x=a := by
  simp only [inspect,List.mem_map,paths_iff]

theorem accounts_iff (d ns b s v a) :
    a ∈ (inspect d ns b s v).accounts ↔
    ∃ x, Schedule d ns b s v x ∧ account d (selected d x)=a := by
  simp only [inspect,List.map_map,List.mem_map,Function.comp_apply,paths_iff]

variable {d : Dossier} {ns : List Note} {b : Pairing} {s : Scope}
  {v : Numbering} {x : Extension}

theorem size (h : Schedule d ns b s v x) :
    b.relation=.addition b.first.filing.amount ∧
    b.first.filing.amount+b.second.filing.amount=x.entry.history.e.claim.limit ∧
    x.award=PaperTotal.both b := by
  have p := h.initial.size
  rw [PaperTotal.Measured,h.combined] at p
  exact p

theorem same (h : Schedule d ns b s v x) :
    x.entry ∈ x.base.plan.course ∧ x.award.source=Series.origin x.entry ∧
    x.award.source=b.source ∧ (right d x.base x.entry).regress=true ∧
    x.entry.row.facts.noRetention=true ∧ (d.question.basis=.atExpense ∨
    Inbox.Breach d.packet x.base.letters d.question.plan.notice.trigger) := by
  obtain ⟨a,j,k⟩ := PaperTotal.member h.initial
  have p := PaperTotal.held h.initial
  exact ⟨a,j,k,p⟩

theorem acted (h : Schedule d ns b s v x) :
    (selected d x).event.elected=some .repeatRegress ∧
    (selected d x).event.decision=decideAt (finish d x) d.question.plan
      (right d x.base x.entry) x.award := by
  have e : (ReturnToDebtor.view d.packet d.question x.base.hearing x.entry).event.source=
      x.award.source := (same h).2.1.symm
  simp only [selected,PaperTotal.revise,if_pos e,and_self]

theorem atEnd (h : Schedule d ns b s v x) (a c n l) :
    (selected d x).event.decision=.due a c n l ↔
      Accrued x.entry.history d.question.plan.trigger x.award n ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d b.source+l=n := by
  have db : x.entry.history.e.claim.debtor=d.terms.original :=
    (PaperTotal.actuals h.initial).1
  have cr : x.entry.history.file.creditor=d.terms.creditor :=
    (PaperTotal.actuals h.initial).2.1
  rw [(acted h).2,PaperTotal.due_iff,PaperTotal.RightAt]
  have ok : Enabled (finish d x) d.question.plan (right d x.base x.entry) x.award :=
    h.initial.allCosts.2.2.1
  rw [and_iff_right ok,←db,←cr,←(same h).2.2.1]
  exact Iff.rfl

theorem paid (h : Schedule d ns b s v x) :
    x.entry.history.file.received=expense d.book b.source := by
  rw [← (same h).2.2.1]
  exact (PaperTotal.actuals h.initial).2.2.1

theorem accrual (h : Schedule d ns b s v x)
    (t : d.question.plan.trigger=.proportional) (a c n l) :
    (selected d x).event.decision=.due a c n l ↔
      (0<expense d.book b.source ∧ n=expense d.book b.source) ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d b.source+l=n := by
  rw [atEnd h,t]
  simp [Accrued,Cause,paid h]

theorem threshold (h : Schedule d ns b s v x)
    (t : d.question.plan.trigger=.receipt1238) (a c n l) :
    (selected d x).event.decision=.due a c n l ↔
      (n=x.entry.history.e.claim.limit ∧ 0<expense d.book b.source ∧
        expense d.book b.source=n) ∧ a=d.terms.original ∧ c=d.terms.creditor ∧
        back d b.source+l=n := by
  rw [atEnd h,t]
  simp [Accrued,Cause,paid h]
  intro _ _ _ eq _
  rw [eq]

theorem submission (h : Schedule d ns b s v x)
    (t : d.question.plan.trigger=.filing1239) (a c n l) :
    (selected d x).event.decision=.due a c n l ↔
      b.first.filing.amount+b.second.filing.amount=n ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d b.source+l=n := by
  have z : Visible x.entry.history x.award := by
    rw [(size h).2.2]
    refine ⟨h.forms.2.1,h.forms.2.2.2.2.2.1.2.2.2.2.2.2.2.2,?_⟩
    intro y u
    cases u
    exact h.forms.2.2.2.2.1.2.2.2.2.2.2.2.2
  rw [atEnd h,t,Accrued,if_pos rfl,and_iff_right z,(size h).2.2]
  exact Iff.rfl

end Dogma.Repeat.ReturnBeforeExpense.Installments
