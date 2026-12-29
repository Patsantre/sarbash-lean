import Dogma.SeparatedGiftRights




set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
namespace Dogma.Repeat.GiftLedger.Separated.GiftTiming
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense own debitOf countBy)
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)
open ReimbursementCost (role comparison)

def asReceipt (r : ReimbursementCost.Payment) : FilingReview.Receipt :=
  ⟨(role r).entry r.day,r.wire.mark,r.wire.amount⟩

def separateReceipt (d : Dossier) (f : Facts) (p : FilingReview.Receipt) :=
  d.book.rows.any fun r =>
    !own d.book r && f.gift r.wire.id == .separate && asReceipt r == p

def Gift (d : Dossier) (f : Facts) (p : FilingReview.Receipt) :=
  ∃ r ∈ d.book.rows, own d.book r=false ∧ f.gift r.wire.id=.separate ∧
    (role r).entry r.day=p.event ∧ r.wire.mark=p.mark ∧ r.wire.amount=p.amount

theorem separate_iff (d f p) : separateReceipt d f p=true ↔ Gift d f p := by
  cases p
  simp [separateReceipt,Gift,List.any_eq_true,asReceipt,and_assoc]

def recounted (d : Dossier) (f : Facts) (r : FilingReview.Row) :=
  {r with previous:=r.previous.filter (fun p => !separateReceipt d f p)}

theorem retained (d f r p) : p ∈ (recounted d f r).previous ↔
    p ∈ r.previous ∧ ¬ Gift d f p := by
  simp [recounted,List.mem_filter,←separate_iff]

theorem papers (d f r) :
    (recounted d f r).filing=r.filing ∧ (recounted d f r).origin=r.origin ∧
    (recounted d f r).collision=r.collision := ⟨rfl,rfl,rfl⟩

theorem changed {d f} {r : FilingReview.Row} (old : r.valid .checkBalance=false)
    (now : (recounted d f r).valid .checkBalance=true) :
    (∃ n, r.problem .checkBalance=some (.aboveBalance n)) ∧
    ∃ p ∈ r.previous, Gift d f p := by
  constructor
  · have form : FilingReview.form r.filing r.origin=none := by
      cases e : FilingReview.form r.filing r.origin
      · rfl
      · simp [FilingReview.Row.valid,FilingReview.Row.problem,recounted,e] at now
    have collision : r.collision=none := by
      cases e : r.collision
      · rfl
      · simp [FilingReview.Row.valid,FilingReview.Row.problem,recounted,e,form] at now
    simp only [FilingReview.Row.valid,FilingReview.Row.problem,form,collision] at old ⊢
    cases e : r.available with
    | none => simp [e] at old
    | some n =>
      refine ⟨n,?_⟩
      by_cases l : n < r.filing.amount
      · simp [l]
      · simp [e,l] at old
  · by_cases x : ∃ p ∈ r.previous, Gift d f p
    · exact x
    have clear : ∀ p ∈ r.previous, (!separateReceipt d f p)=true := by
      intro p j
      cases e : separateReceipt d f p
      · rfl
      · exact False.elim (x ⟨p,j,(separate_iff ..).mp e⟩)
    have keep (xs : List FilingReview.Receipt)
        (ok : ∀ x ∈ xs, (!separateReceipt d f x)=true) :
        xs.filter (fun p => !separateReceipt d f p)=xs := by
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons,ok a (.head _),if_true,
          ih (fun b n => ok b (.tail _ n))]
    have eq : recounted d f r=r := by simp [recounted,keep _ clear]
    rw [eq,old] at now
    contradiction

def extra (d : Dossier) (f : Facts) :=
  match ReturnBeforeExpense.diagnosis d with
  | .error (.checks _ z) => z.hasPlan && z.offersOK &&
      z.documents.all (fun p => (recounted d f p.row).valid .checkBalance)
  | _ => false

def Extra (d : Dossier) (f : Facts) :=
  ∃ p z, ReturnBeforeExpense.diagnosis d=.error (.checks p z) ∧
    z.planIssues=[] ∧ z.offersOK=true ∧
    ∀ a ∈ z.documents, (recounted d f a.row).problem .checkBalance=none

theorem extra_iff (d f) : extra d f=true ↔ Extra d f := by
  have nil (as : List PlanCheck.Issue) : as.isEmpty=true ↔ as=[] := by
    cases as <;> simp [List.isEmpty]
  have clear (p : Option FilingReview.Problem) : p.isNone=true ↔ p=none := by
    cases p <;> simp
  unfold extra Extra
  cases ReturnBeforeExpense.diagnosis d with
  | ok => simp
  | error a =>
    cases a <;> simp [Integrated.Report.hasPlan,nil,List.all_eq_true,
      FilingReview.Row.valid,clear,and_assoc]

end Dogma.Repeat.GiftLedger.Separated.GiftTiming
