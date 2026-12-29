import Dogma.ImmediateMoment
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

def chosen (a : Supplement) : Trigger → Step
  | .dispatch => a.dispatch
  | .delivery => a.delivery

def failed : Step → Prop
  | .made _ q => q=.no
  | .absent => True
  | .unknown => False

theorem missedAction (x s a v) (ch : Channel x s a) (miss : s.outcome v=.missed) :
    failed (chosen a v) := by
  obtain ⟨_,_,all⟩ := (failure ..).mp miss
  rcases ch.2.2 with ⟨_,rfl⟩|⟨m,only,rfl⟩
  · cases v <;> trivial
  have seen : m ∈ known s.asOf s.mail := by rw [only];simp
  obtain ⟨h,e⟩ := List.mem_filter.mp seen
  have f := all m h e
  cases v with
  | dispatch => exact f
  | delivery =>
    cases k : arrival s.asOf m with
    | none => simp [chosen,Link.join,k,failed]
    | some p =>
      simp only [timely,act,k,Option.map,Option.getD] at f
      simpa [chosen,Link.join,k,Stamp.step,failed] using f

theorem noPrompt (p q a y) (miss : failed a)
    (fit : (Step.atCut p q a).2.allows y=true) : y=false := by
  cases a with
  | unknown => contradiction
  | absent => simpa [Step.atCut,Evidence.allows] using fit
  | made t k =>
    change k=.no at miss
    subst k
    cases ea : earlier p t <;> cases eb : t==q <;> cases et : earlier t q <;>
      simp [Step.atCut,ea,eb,et,Evidence.allows] at fit <;> try contradiction
    all_goals exact fit

theorem coincide (i x s v u o)
    (ok : combine i x s ⟨v,.literal⟩=.ok (u,o))
    (miss : s.outcome v=.missed) (p) (appears : p ∈ o.possible) :
    p.refund=p.regress ∧ (o.episode.file.noRetention=.yes → p=⟨true,true⟩) := by
  obtain ⟨z,a,k,_,_,_,_,_,_,hit,_,_,_,menu⟩ := oneCase _ _ _ _ _ _ ok
  obtain ⟨w,can,f,g⟩ := (menu p).mp appears
  have h := missedAction _ _ _ _ k miss
  have neg : match (generalizing := false) v with
    | .dispatch => w.timelySend=false
    | .delivery => w.timelyDelivery=false := by
    cases v with
    | dispatch => exact noPrompt _ _ _ _ h can.1.2.1
    | delivery => exact noPrompt _ _ _ _ h can.1.2.2.2.1
  have eq : p.refund=p.regress := Bool.eq_iff_iff.mpr (Iff.intro
    (fun a => g.mpr ⟨f.mp a,neg,trivial⟩) (fun a => f.mpr (g.mp a).1))
  refine ⟨eq,fun paid => ?_⟩
  have world := (Positions.actual _ _ _ hit w).mpr can
  have allowed := world.2.2.2.2.2.2.1
  rw [paid] at allowed
  have t : p.refund=true := f.mpr allowed
  cases p
  rw [Rights.mk.injEq]
  exact ⟨t,eq.symm.trans t⟩

theorem exactMenu (i x s v u o)
    (ok : combine i x s ⟨v,.literal⟩=.ok (u,o))
    (miss : s.outcome v=.missed) (no : o.episode.file.noRetention=.yes) (p) :
    p ∈ o.possible ↔ p=⟨true,true⟩ := by
  have eq : ∀ q ∈ o.possible, q=⟨true,true⟩ := fun q h => (coincide _ _ _ _ _ _ ok miss q h).2 no
  refine ⟨eq _,fun h => ?_⟩
  have live := ((together_iff ..).mp ok).2.2.2.2
  cases a : o.possible with
  | nil => contradiction
  | cons q qs =>
    have e := eq q (by simp [a])
    simp [h,e]

end Dogma.Repeat.Immediate
