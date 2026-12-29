import Dogma.RegressTwoParts



set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace Dogma.Repeat.ReturnBeforeExpense.Installments
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense debitOf countBy)
open PaperTotal (Numbering Pairing Award Extension target Target Indexed Admissible decideAt
  Enabled Visible Accrued Checked selected finish)

variable {d : Dossier} {ns : List Note} {b : Pairing} {s : Scope}
  {v : Numbering} {x : Extension} {pre post : List Cash} {r : Cash}

theorem cap (h : Schedule d ns b s v x) {t : Award} (z : Size b r t) :
    t.amount ≤ x.entry.history.e.claim.limit := by
  have sum := (size h).2.1
  rcases z with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Nat.le_of_eq sum
  · change b.first.filing.amount ≤ _
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq sum)

theorem before (h : Schedule d ns b s v x) (split : d.prior.payouts=pre++r::post) :
    r.source=b.source ∧ (r.payer,r.payee)=(d.terms.creditor,d.terms.original) ∧
    0<r.amount ∧ (atRow x.entry.history pre r).file.received=priorExpense d r ∧
    ∃ n l, decideAt (atRow x.entry.history pre r) d.question.plan (right d x.base x.entry)
        (phase b r)=.due r.payee r.payer n l ∧
      total b.source pre+l=n ∧ r.amount≤l ∧ n≤x.entry.history.e.claim.limit ∧
      (d.question.plan.trigger=.receipt1238 ∨ d.question.plan.trigger=.fullReceipt ∨
        d.question.plan.trigger=.proportional → n≤priorExpense d r) := by
  obtain ⟨j,a,sz,_,_,good⟩ := h.each pre r post split
  obtain ⟨_,_,m,⟨_,_,_,_,_,p,u⟩,n,l,g,limit⟩ := good
  have law := (PaperTotal.due_iff ..).mpr g
  have sum : total r.source pre+l=n := g.2.2.2.2
  have bound := PaperTotal.threshold g (cap h sz)
  have roles := PaperTotal.actuals h.initial
  have debtor : x.entry.history.e.claim.debtor=d.terms.original := roles.1
  have cr : x.entry.history.file.creditor=d.terms.creditor := roles.2.1
  refine ⟨j,by rw [←cr,←debtor]; exact p,u,m,n,l,?_,?_,limit,bound.1,?_⟩
  · rw [(phase_iff ..).mpr sz]; exact law
  · rw [←j]; exact sum
  · rw [←m]; exact bound.2.1

theorem inOrder (h : Schedule d ns b s v x) (split : d.prior.payouts=pre++r::post)
    (t : d.question.plan.trigger=.proportional) :
    total b.source pre + r.amount ≤ priorExpense d r := by
  obtain ⟨_,_,_,_,n,l,_,a,b,_,c⟩ := before h split
  exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_trans (Nat.le_of_eq a) (c (.inr (.inr t))))

theorem earlyAct (h : Schedule d ns b s v x)
    (split : d.prior.payouts=pre++r::post) (noCash : old d pre r=some .noReceipt)
    (later : (stampOf b.second).earlier (atEvent r.event)≠true) :
    d.question.plan.trigger=.filing1239 ∧ priorExpense d r=0 ∧
    (stampOf b.first).earlier (atEvent r.event)=true ∧
    (ns.filter fun x => x.row.id==r.id)=[⟨r,.document b.first.key⟩] ∧
    total b.source pre+r.amount≤b.first.filing.amount := by
  have j := h.each pre r post split
  have ok := beforeFunds (filed j later).2.2 noCash
  have sz : Size b r (PaperTotal.unit b.source b.first) := .inr ⟨later,rfl⟩
  obtain ⟨q,g,k,_,u,t⟩ := PaperTotal.beforeCash ok noCash (cap h sz)
  rw [j.1] at t
  exact ⟨q,g,k,u,t⟩

theorem notHealed (split : d.prior.payouts=pre++r::post)
    (t : d.question.plan.trigger=.receipt1238)
    (amount : priorExpense d r < x.entry.history.e.claim.limit) :
    x ∉ paths d ns b s v := by
  intro h
  obtain ⟨_,_,_,known,n,l,u,_⟩ := before ((paths_iff ..).mp h) split
  have e := ((PaperTotal.due_iff ..).mp u).2.1
  rw [PaperTotal.Accrued,t,if_neg (by decide)] at e
  have paid : (atRow x.entry.history pre r).file.received =
      x.entry.history.e.claim.limit := e.2.2
  exact (Nat.ne_of_lt amount) (known.symm.trans paid)

theorem noDouble (h : Schedule d ns b s v x) {a c n l}
    (p : (selected d x).event.decision=.due a c n l) :
    back d b.source+l=n ∧ n≤x.entry.history.e.claim.limit ∧
      (d.question.plan.trigger=.proportional → n=expense d.book b.source) ∧
      (back d b.source=n → l=0) := by
  have z := ((atEnd h ..).mp p).2.2.2
  have bd := (PaperTotal.bounds (PaperTotal.admission h.initial)).2.2.1
  rw [(acted h).2] at p
  have limit := PaperTotal.threshold ((PaperTotal.due_iff ..).mp p) bd
  refine ⟨z,limit.1,?_,by omega⟩
  intro t
  rw [← (acted h).2] at p
  exact ((accrual h t ..).mp p).1.2

theorem noReuse (h : Schedule d ns b .portion v x) (i : Note) (g : i ∈ ns)
    (m : ceiling d b i.link=some i.row.amount) :
    charged ns i.link≤i.row.amount := by
  obtain ⟨a,j,z⟩ := capacity h.claims g
  rw [m] at j
  cases j
  exact z

theorem public_iff (d ns b s v a c n l) :
    (∃ z ∈ (inspect d ns b s v).decisions, z.event.decision=.due a c n l) ↔
    ∃ x, Schedule d ns b s v x ∧ Accrued x.entry.history d.question.plan.trigger x.award n ∧
      a=d.terms.original ∧ c=d.terms.creditor ∧ back d b.source+l=n := by
  constructor
  · rintro ⟨z,g,p⟩
    obtain ⟨x,h,rfl⟩ := (decisions_iff ..).mp g
    exact ⟨x,h,(atEnd h ..).mp p⟩
  · rintro ⟨x,h,q⟩
    exact ⟨_,(decisions_iff ..).mpr ⟨x,h,rfl⟩,(atEnd h ..).mpr q⟩

end Dogma.Repeat.ReturnBeforeExpense.Installments
