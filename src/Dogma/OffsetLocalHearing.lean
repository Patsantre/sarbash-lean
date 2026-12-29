import Dogma.OffsetLocalTrace
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
theorem tied (f : Hearing.File) (ok : checked f) :
    Identified (caseFile f).d ↔ LocalKey.Tied f.d := by
  obtain ⟨_,u,v,w,_⟩ := designated _ ok
  simp only [Identified,caseFile,statement,words,LocalKey.Tied,u,v]
  simp [encode,bond,serial] at w ⊢
  simp [w]

theorem directParty (v f) (ok : checked f) :
    Direction v (caseFile f).d ↔ Direction v f.d := by
  rw [←direction_iff,←direction_iff,(designated _ ok).2.2.2.2 v]

theorem admissible (v f t good) (ok : checked f) :
    Hearing.threshold v (caseFile f) t good=true ↔ LocalKey.Admission v f t good := by
  rw [Hearing.threshold_iff]
  unfold Hearing.Test LocalKey.Admission
  rw [tied _ ok,directParty _ _ ok]
  cases k : v.mature <;> simp only [Hearing.point,Hearing.adjusted,k] <;> rfl

theorem equivalent (v f t) (ok : checked f) :
    Hearing.verdict v (caseFile f) t=Hearing.verdict v (LocalKey.coded f) t := by
  unfold Hearing.verdict
  refine congrArg (Evidence.conclude f.availableRight.options) ?_
  funext g
  rw [Bool.eq_iff_iff,admissible _ _ _ _ ok,LocalKey.admissible]

theorem affirmative (v f t) :
    Hearing.verdict v f t=.yes ↔ f.availableRight=.yes ∧ Hearing.threshold v f t true=true := by
  have no : Hearing.threshold v f t false=false := by simp [Hearing.threshold]
  rw [Hearing.verdict]
  cases f.availableRight <;> cases i : Hearing.threshold v f t true <;>
    simp [Evidence.conclude,Evidence.options,Evidence.allows,no,i]

theorem checkedAt (f c e) (ok : checked f) (txt : c.text=f.d.notice.what) :
    checked (stamped f c e)=true := by
  have eq (v) : address v (caseFile (stamped f c e)).d=address v (stamped f c e).d :=
    (designated f ok).2.2.2.2 v
  obtain ⟨a,b,d,j,_⟩ := designated f ok
  have z : id f.d.active.b≠id f.d.passive.b := by
    intro q;exact j ((distinct ..).mpr q)
  simp only [checked,eq,beq_self_eq_true,Bool.and_true,decide_eq_true_eq]
  exact ⟨a,by simpa [stamped,changeNotice,txt] using b,
    by simpa [stamped,changeNotice,txt] using d,z⟩

theorem permission (v f c e) (ok : checked f) (txt : c.text=f.d.notice.what) :
    Hearing.verdict v (stamped (caseFile f) (copyOf f c) (action e)) e.time=.yes ↔
      f.availableRight=.yes ∧ LocalKey.Admission v (stamped f c e) e.time true := by
  have h : stamped (caseFile f) (copyOf f c) (action e)=caseFile (stamped f c e) := by
    unfold stamped
    rw [(eventTime e).2.1];rfl
  rw [h,affirmative,admissible _ _ _ _ (checkedAt f c e ok txt)]
  rfl
end Dogma.Offset.Register.Audit.Catalog
