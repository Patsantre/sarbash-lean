import Dogma.OffsetRoleTitles
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles

def runPolicy (p : Policy) := policy p .active

theorem samePair (g f p) (fit : Sound g f) :
    Hearing.adjusted (runPolicy p).law (encode g f)=f.d := by
  simp [Hearing.adjusted,runPolicy,policy,encode,title,Title.asActive,fit.1]

theorem before (g f p) (fit : Sound g f) (t) :
    Hearing.point (runPolicy p).law (encode g f) t=Hearing.point p.law f t := by
  rw [Hearing.point,Hearing.point,samePair _ _ _ fit,adjusted _ _ fit.1]
  rfl

theorem respects (g f p) (fit : Sound g f) (t) :
    Hearing.verdict (runPolicy p).law (encode g f) t=Hearing.verdict p.law f t := by
  unfold Hearing.verdict
  refine congrArg (Evidence.conclude f.availableRight.options) ?_
  funext u
  simp only [Hearing.threshold,before _ _ _ fit,samePair _ _ _ fit,adjusted _ _ fit.1]
  rfl

theorem stamp (g f c e) :
    stamped (encode g f) c e=encode g (stamped f c e) := rfl

theorem still (g f) (fit : Sound g f) (c e) : Sound g (stamped f c e) := fit

theorem ordinary (g f p) (fit : Sound g f) (s e c who) :
    decideAct (runPolicy p) s e c who (encode g f)=decideAct p s e c who f := by
  have eq := respects _ _ p (still _ _ fit c e) e.time
  rw [←stamp] at eq
  unfold stamped at eq
  simp only [decideAct,eq]
  rfl

theorem posted (g f p) (fit : Sound g f) (s e c who i a b n) :
    Mandate.Founded (runPolicy p) s e c who (encode g f) i a b n ↔
    Mandate.Founded p s e c who f i a b n := by
  rw [←Mandate.net_iff,←Mandate.net_iff,ordinary _ _ p fit]

theorem reasons (g f p) (fit : Sound g f) (s e c) :
    Detail.describe (runPolicy p) s e c (encode g f)=Detail.describe p s e c f := by
  have h := still _ _ fit c e
  simp only [Detail.describe,Detail.checks,Detail.dates,Detail.found,stamp,
    before _ _ p h,samePair _ _ p h,adjusted _ _ h.1,respects _ _ p h]
  rfl

theorem qualification (g f) (fit : Sound g f) (v w x) :
    let q := Veto.qualify v (Ban.terms w f) f x
    Sound g q ∧
      Veto.qualify v (Ban.terms w (encode g f)) (encode g f) x=encode g q := ⟨fit,rfl⟩

end Dogma.Offset.Register.Audit.Dates.Roles
