import Dogma.NoticeSpent
set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption

def finish (c : Funding.Context) (rs : List Funding.Receipt) (o : Outcome) : Backup.Answer :=
  let a := o.cover c.rule
  {a with maximum:=Funding.amount c rs a}



def decideCase (h : History) (p : Funding.Terms) (m : Membership) (r : Rule) (v : OldReading) :
    Option (Outcome × Backup.Answer) := do
  let c := context h p m r v
  let q ← entry h
  guard (Funding.identified c)
  let rs ← trace c
  let o : Outcome := ⟨q,evaluatePhase m r h⟩
  return (o,finish c rs o)

def Basis (h : History) (c : Funding.Context) (q : Point) (rs : List Funding.Receipt) :=
  Good h q ∧ Funding.Identified c ∧ Prepaid c rs

theorem assess_iff (h p m r v q y a) :
    decideCase h p m r v=some (⟨q,y⟩,a) ↔
      ∃ rs, Basis h (context h p m r v) q rs ∧ Reason m r h y ∧
        finish (context h p m r v) rs ⟨q,y⟩=a := by
  let c := context h p m r v
  constructor
  · intro ok
    cases e : entry h with
    | none => simp [decideCase,e] at ok
    | some b =>
      cases t : trace c with
      | none => simp [decideCase,e,← show c=context h p m r v from rfl,t,guard] at ok
      | some rs =>
        simp [decideCase,e,← show c=context h p m r v from rfl,t,guard] at ok
        obtain ⟨w,⟨rfl,rfl⟩,rfl⟩ := ok
        have u := (entry_iff ..).mp e
        exact ⟨rs,⟨u,(Funding.document ..).mp w,(trace_iff ..).mp t⟩,(reason_iff _ _ _ _ _ u).mp rfl,rfl⟩
  · rintro ⟨rs,⟨g,d,t⟩,why,rfl⟩
    have eq := (reason_iff _ _ _ _ _ g).mpr why
    simp [decideCase,(entry_iff ..).mpr g,(Funding.document ..).mpr d,(trace_iff ..).mpr t,eq,guard]

theorem accounting (h p m r v q y a) (ok : decideCase h p m r v=some (⟨q,y⟩,a)) :
    ∃ s d rs, Backup.current h.file = .ok (s,d) ∧ d.finding = .transferred ∧
      d.effective = some q.changed ∧ q.changed = Cession.Archive.clock h.course.transfer ∧
      q.balance = h.file.record.debt.claim.quantity - s.account.received ∧
      q.limit = bound h.file.security q.balance ∧
      Funding.checked (context h p m r v)=some rs ∧
      finish (context h p m r v) rs ⟨q,y⟩=a := by
  obtain ⟨rs,⟨⟨w,here,_⟩,_,t⟩,_,aa⟩ := (assess_iff ..).mp ok
  obtain ⟨s,d,_,a,e,f,_,_,_,_,_,b,k⟩ := w
  exact ⟨s,d,rs,a,f,e,here.2.2.2.2.2.1.symm,b,k,sameReceipts _ _ ((trace_iff ..).mpr t),aa⟩

theorem bothLimits (h p m r v o a n k)
    (ok : decideCase h p m r v=some (o,a)) (paid : a.maximum=some n)
    (cap : p.contract.totalPaymentLimit=some k) :
    ∃ rs, Funding.checked (context h p m r v)=some rs ∧
      n ≤ k-(p.principalBefore+p.paidElsewhere+Funding.outlay (context h p m r v) rs) ∧
      (∀ b,(o.cover v).maximum=some b → n≤b) := by
  rcases o with ⟨q,y⟩
  obtain ⟨rs,⟨_,d,t⟩,_,rfl⟩ := (assess_iff ..).mp ok
  let c := context h p m r v
  let ans := (Outcome.cover ⟨q,y⟩ v)
  have z := Funding.tightened _ _ _ (show Funding.amount c rs ans=some n from paid)
  have l := z.1 _ (Funding.contract c rs _ cap)
  rw [Funding.add _ _ d.2.1] at l
  refine ⟨rs,sameReceipts _ _ ((trace_iff ..).mpr t),l,?_⟩
  intro b e
  have w : ∃ j,Funding.tighten (Funding.capital c rs) ans.maximum=some j := by
    change ans.maximum=some b at e
    rw [e]
    cases Funding.capital c rs <;> simp [Funding.tighten]
  obtain ⟨j,f⟩ := w
  exact Nat.le_trans (z.2.1 _ f) ((Funding.tightened _ _ _ f).2.1 _ e)
end Dogma.SuretyNoticePart.Funded
