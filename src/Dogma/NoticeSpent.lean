import Dogma.SuretyNoticePartBoundary
import Dogma.AssumedSuretyFunds



set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption

def context (h : History) (p : Funding.Terms) (m : Membership) (r : Rule) (v : OldReading) :
    Funding.Context := ⟨h.file,h.papers,p,m,r.start,v⟩

def early (c : Funding.Context) (e : Payment) :=
  let b := c.file.security
  e.payer==b.provider && e.receipt.debt==b.ref.debt && e.receipt.day==e.time.day &&
    e.receipt.part==.principal && !e.time.before b.validFrom &&
    !(whenAt c.file).before e.time && c.text.contract.activeOn e.time.day &&
    e.time.before (Cession.Archive.clock c.notice.course.transfer) &&
    e.forParty==b.ref.original

theorem before_iff (c e) : early c e=true ↔
    e.time.before (Cession.Archive.clock c.notice.course.transfer)=true ∧
    Funding.correct c e=true := by
  by_cases u : e.time.before (Cession.Archive.clock c.notice.course.transfer)=true
  · simp only [early,Funding.correct,Funding.authorized,u,if_true,Bool.and_eq_true,true_and,and_true]
  simp only [early,Funding.correct,Bool.and_eq_true,u,and_false,false_and]

def trace (c : Funding.Context) : Option (List Funding.Receipt) := do
  let .ok (s,_) := Backup.current c.file | none
  guard (decide (c.file.security.provider ∉ s.carriedWithoutCapacity))
  let items := s.thirdSuretyPayments.filter (Funding.inScope c)
  guard (items.all (early c))
  return items.map ThirdSuretyPayment.receipt

def Prepaid (c : Funding.Context) (rs : List Funding.Receipt) :=
  ∃ s d, Backup.current c.file=.ok (s,d) ∧
    c.file.security.provider∉s.carriedWithoutCapacity ∧
    (∀ e,e∈s.thirdSuretyPayments → Funding.inScope c e=true →
      e.time.before (Cession.Archive.clock c.notice.course.transfer)=true ∧
      Funding.correct c e=true) ∧
    (s.thirdSuretyPayments.filter (Funding.inScope c)).map ThirdSuretyPayment.receipt=rs

theorem trace_iff (c rs) : trace c=some rs ↔ Prepaid c rs := by
  cases h : Backup.current c.file with
  | error e => simp [trace,h,Prepaid]
  | ok z =>
    rcases z with ⟨s,d⟩
    simp [trace,Prepaid,h,guard,List.all_eq_true,List.mem_filter,before_iff,and_assoc]

theorem sameReceipts (c rs) (ok : trace c=some rs) : Funding.checked c=some rs := by
  obtain ⟨s,d,k,b,m,r⟩ := (trace_iff ..).mp ok
  exact (Funding.selected ..).mpr ⟨s,d,k,b,fun e mem yes => (m e mem yes).2,r⟩

def Good (h : History) (q : Point) :=
  Valid h.file q ∧ Here h.file h.papers q ∧ h.cut.through h.file.seen=true ∧
  Exact.Ordered h.course h.cut ∧ Causal h.post h.papers.later

def entry (h : History) : Option Point :=
  (point h.file).bind fun q =>
    if matchesNotice h.file h.papers q && h.cut.through h.file.seen &&
        Exact.ok h.course h.cut && h.papers.later.all (coherent h.post)
    then some q else none

theorem entry_iff (h q) : entry h=some q ↔ Good h q := by
  simp only [entry,Good,← extract,← located,← Exact.ordered_iff,← causal_iff]
  cases a : point h.file with
  | none => simp
  | some p =>
    by_cases eq : p = q
    · subst p
      simp [Bool.and_eq_true,and_assoc]
    simp [eq]

theorem reason_iff (m r h q y) (d : Good h q) :
    evaluatePhase m r h = y ↔ Reason m r h y := by
  have o := d.2.2.2.1
  have c := d.2.2.2.2
  cases ht : h.term with
  | unknown =>
    cases y with
    | resolved s =>
      cases s <;> simp [evaluatePhase,ht,Reason,Prior,List.any_eq_true,Exact.earlier_iff]
      all_goals split <;> simp_all
    | _ =>
      simp [evaluatePhase,ht,Reason,Prior,List.any_eq_true,Exact.earlier_iff]
      all_goals split <;> simp_all
  | established =>
    let a := assess m r h.course h.cut h.post h.papers.early h.papers.later
    have yes (s : Status) : evaluatePhase m r h = .resolved s ↔ a = some s := by
      simp only [evaluatePhase,ht,a]
      cases assess m r h.course h.cut h.post h.papers.early h.papers.later <;> simp
    have missing : evaluatePhase m r h = .needReceipt ↔ a = none := by
      simp only [evaluatePhase,ht,a]
      cases assess m r h.course h.cut h.post h.papers.early h.papers.later <;> simp
    cases y with
    | needTerm =>
      simp only [evaluatePhase,ht,Reason]
      split <;> simp
    | needReceipt =>
      rw [missing,Reason,ht]
      exact unresolved_iff _ _ _ _ _ _ _ o c
    | resolved s =>
      rw [yes]
      dsimp only [a]
      rw [assess_iff]
      cases s <;> simp [Grounds,o,c,Reason,ht,Approval,Gap,Past]

end Dogma.SuretyNoticePart.Funded
