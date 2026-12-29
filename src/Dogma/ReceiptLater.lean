import Dogma.ActiveLoan



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later
open Receipt

inductive When where | atReceipt | ongoing
  deriving Repr, DecidableEq

def later (s : Scene) :=
  s.ask.any fun a => a.debt==s.b.key && a.event==s.transfer.uid &&
    a.sender==s.b.debtor && a.recipient==s.b.creditor &&
    s.transfer.time.earlier a.whenAt && a.whenAt.through s.cut

def LaterRequest (s : Scene) :=
  ∃ a, s.ask=some a ∧ a.debt=s.b.key ∧ a.event=s.transfer.uid ∧
    a.sender=s.b.debtor ∧ a.recipient=s.b.creditor ∧
    s.transfer.time.earlier a.whenAt=true ∧ a.whenAt.through s.cut=true

theorem later_iff (s) : later s=true ↔ LaterRequest s := by
  cases k : s.ask <;> simp [later,LaterRequest,k,Option.any,and_assoc]

def openDuties (v : When) (m : Receipt.Mode) (s : Scene) (r : Report) :=
  let subsequent := v==.ongoing && later s
  let addMark := subsequent && s.related m && !s.canReturn
  let need := r.duty.need
  Need.mk ((need.signed || subsequent) && !r.seen.signed)
    (need.original && r.delivered.isNone) ((need.lossMark || addMark) && !r.seen.lossMark)

def check (v : When) (f : File) (e : Entry) :=
  (one f [] e).map fun r =>
    let s := scene (history f [] e) r.duty.state e.papers
    (r.duty.state.after.openAmount,r.duty.need,openDuties v f.mode s r)

theorem dueNow (v f e n initial outstanding) :
    check v f e=some (n,initial,outstanding) ↔
      ∃ r, ReadAt f [] e r ∧ r.duty.state.after.openAmount=n ∧ r.duty.need=initial ∧
        openDuties v f.mode (scene (history f [] e) r.duty.state e.papers) r=outstanding := by
  simp only [check,←one_iff]
  cases _h : one f [] e <;> simp [Option.map,and_assoc]

theorem signature (v f e r) (h : ReadAt f [] e r) :
    let s := scene (history f [] e) r.duty.state e.papers
    (openDuties v f.mode s r).signed=true ↔
      (Asked s ∨ Mark s f.mode ∨ v=.ongoing ∧ LaterRequest s) ∧ r.seen.signed=false := by
  have k := h.2.1.2.2.2.1
  simp only [openDuties,Bool.and_eq_true,Bool.or_eq_true,k,later_iff,beq_iff_eq,Bool.not_eq_true',or_assoc]

theorem lossNote (v f e r) (h : ReadAt f [] e r) :
    let s := scene (history f [] e) r.duty.state e.papers
    (openDuties v f.mode s r).lossMark=true ↔
      (Mark s f.mode ∨ v=.ongoing ∧ LaterRequest s ∧ Applies s f.mode ∧ s.canReturn=false) ∧
       r.seen.lossMark=false := by
  have k := h.2.1.2.2.2.2.2
  simp only [openDuties,Bool.and_eq_true,Bool.or_eq_true,k,later_iff,beq_iff_eq,
    Bool.not_eq_true',related_iff,and_assoc]

theorem proposal (s r m) :
    ((openDuties .ongoing m s r).signed=true ∧ (openDuties .atReceipt m s r).signed=false) ↔
      LaterRequest s ∧ r.duty.need.signed=false ∧ r.seen.signed=false := by
  rw [←later_iff]
  cases a : r.duty.need.signed <;> cases b : r.seen.signed <;>
    simp [openDuties,a,b]

theorem samePayment (v w f e n initial q) (h : check v f e=some (n,initial,q)) :
    ∃ r, check w f e=some (n,initial,r) ∧ r.original=q.original := by
  obtain ⟨r,ok,rfl,rfl,rfl⟩ := (dueNow ..).mp h
  exact ⟨_,(dueNow ..).mpr ⟨r,ok,rfl,rfl,rfl⟩,rfl⟩

end Dogma.Bilateral.History.Papers.Later
