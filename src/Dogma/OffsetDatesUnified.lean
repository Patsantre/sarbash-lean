import Dogma.OffsetPrecheck
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Offset.Register.Audit.Dates

def policy (p : Policy) (t : Hearing.TimeRule) :=
  {p with law:={p.law with mature:=t}}

theorem adjusted (v : Hearing.Policy) (f : Hearing.File)
    (h : f.canPrepay=f.d.passive.permittedEarly) :
    Hearing.adjusted v f=f.d := by simp [Hearing.adjusted,h]

theorem verdict (p t u f cut) (h : Hearing.File.canPrepay f=f.d.passive.permittedEarly) :
    Hearing.verdict (policy p t).law f cut=Hearing.verdict (policy p u).law f cut := by
  unfold Hearing.verdict
  apply congrArg (Evidence.conclude _)
  funext w
  simp only [Hearing.threshold,Hearing.point,adjusted _ _ h,policy]

theorem report (f : Hearing.File) (ok : f.canPrepay=f.d.passive.permittedEarly) (p t u s e c) :
    Detail.describe (policy p t) s e c f=Detail.describe (policy p u) s e c f := by
  have a : (stamped f c e).canPrepay=(stamped f c e).d.passive.permittedEarly := ok
  simp only [Detail.describe,Detail.checks,Detail.dates,Detail.found,Hearing.point,
    adjusted _ _ a,verdict p t u _ _ a,volume]
  rfl

theorem action (f : Hearing.File) (ok : f.canPrepay=f.d.passive.permittedEarly) (p t u s e c who) :
    decideAct (policy p t) s e c who f=decideAct (policy p u) s e c who f := by
  have a : (stamped f c e).canPrepay=(stamped f c e).d.passive.permittedEarly := ok
  have result := verdict p t u _ e.time a
  unfold stamped at result
  simp only [decideAct,result]
  rfl

theorem why (f : Hearing.File) (ok : f.canPrepay=f.d.passive.permittedEarly) (p t u s e c) :
    refusal (policy p t) s e c f=refusal (policy p u) s e c f := by
  have a : (stamped f c e).canPrepay=(stamped f c e).d.passive.permittedEarly := ok
  rw [refusal,refusal,verdict p t u _ _ a]
  rfl

theorem independent (g r e) (fit : Fit g r e) (p t u s) :
    inspect r (policy p t) s e=inspect r (policy p u) s e ∧
    (∀ d, explain r (policy p t) s e d=explain r (policy p u) s e d) ∧
    ∀ m, Detail.cause m r (policy p t) s e=Detail.cause m r (policy p u) s e := by
  cases type : e.what with
  | payment => simp [inspect,explain,Detail.cause,type]
  | delivery k who =>
    cases cp : r.copies k with
    | none =>
      refine ⟨by simp [inspect,type,delivered,cp],?_,by simp [Detail.cause,type,cp]⟩
      intro d;cases d <;> simp [explain,type,cp]
    | some c =>
      cases src : r.acts c.act with
      | none =>
        refine ⟨by simp [inspect,type,delivered,cp,src],?_,by simp [Detail.cause,type,cp,src]⟩
        intro d;cases d <;> simp [explain,type,cp,src]
      | some f =>
        have yes := (fit _ _ _ _ type cp src).1
        refine ⟨by simp [inspect,type,delivered,cp,src,action _ yes p t u],?_,
          by simp [Detail.cause,type,cp,src,report _ yes p t u]⟩
        intro d;cases d <;> simp [explain,type,cp,src,why _ yes p t u]

theorem sameRow (g r e) (fit : Fit g r e) (p t u s m) :
    row m r (policy p t) s e=row m r (policy p u) s e := by
  obtain ⟨a,b,_⟩ := independent _ _ _ fit p t u s
  simp only [row,decideRow,a,b]

theorem samePrefix (g r m p t u es s) (fit : ∀ e ∈ es, Fit g r e) :
    advance m r (policy p t) s es=advance m r (policy p u) s es ∧
    Detail.explainRows m r (policy p t) s es=Detail.explainRows m r (policy p u) s es := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨h,l⟩ := List.forall_mem_cons.mp fit
    have same := sameRow _ _ _ h p t u s m
    have why' := (independent _ _ _ h p t u s).2.2 m
    simp only [advance,Detail.explainRows,same,why']
    cases row m r (policy p u) s e with
    | error => exact ⟨rfl,rfl⟩
    | ok v =>
      obtain ⟨a,b⟩ := ih (apply s v.action) l
      simp [a,b]
end Dogma.Offset.Register.Audit.Dates
