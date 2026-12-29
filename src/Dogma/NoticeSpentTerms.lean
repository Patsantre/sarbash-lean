import Dogma.SuretyNoticePartTerm
import Dogma.NoticeSpentStable
set_option autoImplicit false
namespace Dogma.SuretyNoticePart.Funded.Terms
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety
open Obligations.DebtAssumption


theorem fixed (h p m r v q rs n) :
    Basis (h.withTerm (some n)) (context (h.withTerm (some n)) p m r v) q rs ↔
    Basis h (context h p m r v) q rs := by
  have i : Funding.inScope (context (h.withTerm (some n)) p m r v) =
      Funding.inScope (context h p m r v) := funext (fun _ => rfl)
  simp only [Basis,Prepaid,← before_iff,i]
  exact Iff.rfl

theorem paid (h p m r v n) :
    trace (context (h.withTerm (some n)) p m r v) =
    trace (context h p m r v) := by
  have i : Funding.inScope (context (h.withTerm (some n)) p m r v) =
      Funding.inScope (context h p m r v) := funext (fun _ => rfl)
  have eq (rs) : trace (context (h.withTerm (some n)) p m r v) = some rs ↔
      trace (context h p m r v) = some rs := by
    simp only [trace_iff,Prepaid,← before_iff,i]
    exact Iff.rfl
  cases e : trace (context h p m r v) with
  | some rs => exact (eq rs).mpr e
  | none =>
    cases t : trace (context (h.withTerm (some n)) p m r v) with
    | none => rfl
    | some rs => exact ((eq rs).mp t).symm.trans e

private theorem starts (b : Clock) (h : History) (n) :
    start b (h.withTerm (some n)).course = start b h.course := by cases b <;> rfl

private theorem fits (r : Rule) (h : History) (n) (lo : horizon r h ≤ n)
    (t : Moment) (u : t.through h.cut = true) :
    t.day ≤ (start r.start (h.withTerm (some n)).course).day + n := by
  rw [starts]
  unfold horizon at lo
  rw [Moment.through_iff] at u
  omega

private theorem onTime (r : Rule) (h : History) (n k) (lo : horizon r h ≤ k)
    (a : Exact.Answer) (t : Timely r.start (h.withTerm (some n)).course h.cut a) :
    Timely r.start (h.withTerm (some k)).course h.cut a := by
  obtain ⟨s,d,w,e,c,b,u,_⟩ := t
  rw [starts] at b
  refine ⟨s,d,w,e,c,?_,u,fits r h k lo _ u⟩
  rw [starts]
  exact b

private theorem ok (m r h n k) (lo : horizon r h ≤ k) :
    Approval m r (h.withTerm (some n)) → Approval m r (h.withTerm (some k)) := by
  rintro (q|⟨a,i,t,e|⟨u,b,v,_⟩⟩)
  · exact .inl q
  · exact .inr ⟨a,i,onTime r h n k lo a t,.inl e⟩
  exact .inr ⟨a,i,onTime r h n k lo a t,.inr ⟨u,b,v,fits r h k lo u v⟩⟩

private theorem gap (r h n k) (lo : horizon r h ≤ k) :
    Gap r (h.withTerm (some n)) → Gap r (h.withTerm (some k)) := by
  rintro ⟨e,a,i,t,g⟩
  exact ⟨e,a,i,onTime r h n k lo a t,g⟩


theorem same (m r h y n k) (lo : horizon r h ≤ n) (hi : horizon r h ≤ k) :
    Reason m r (h.withTerm (some n)) y ↔ Reason m r (h.withTerm (some k)) y := by
  have u := Iff.intro (ok m r h n k hi) (ok m r h k n lo)
  have w := Iff.intro (gap r h n k hi) (gap r h k n lo)
  have b : Past r (h.withTerm (some n)) ↔ Past r (h.withTerm (some k)) := by
    rw [past_iff,past_iff]; omega
  have j (i) : (h.withTerm (some i)).term = .established := rfl
  cases y with
  | resolved z => cases z <;> simp only [Reason,j,u,w,b]
  | _ => simp only [Reason,j,u,w,b]

theorem period (h p m r v q y a n) :
    decideCase (h.withTerm (some n)) p m r v=some (⟨q,y⟩,a) ↔
    (∃ rs, Basis h (context h p m r v) q rs ∧
      finish (context h p m r v) rs ⟨q,y⟩=a) ∧ Reason m r (h.withTerm (some n)) y := by
  rw [Funded.assess_iff]
  simp only [fixed]
  constructor
  · rintro ⟨rs,b,t,e⟩
    exact ⟨⟨rs,b,e⟩,t⟩
  rintro ⟨⟨rs,b,e⟩,t⟩
  exact ⟨rs,b,t,e⟩

end Dogma.SuretyNoticePart.Funded.Terms
