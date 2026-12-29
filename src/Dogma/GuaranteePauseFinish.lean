import Dogma.GuaranteePauseNotice
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Guarantee.Pause



inductive EndView where
  | actual | scheduled
  deriving Repr, DecidableEq

def cutoff (v : EndView) (s : Suspension) :=
  match v,s.release with
  | .actual,some x => if x.earlier (resume s) then x else resume s
  | _,_ => resume s

theorem early_iff (s : Suspension) (t : Moment) : t.earlier (cutoff .actual s)=true ↔
    t.earlier (resume s)=true ∧ ∀ x, s.release=some x → t.earlier x=true := by
  cases a : s.release with
  | none => simp [cutoff,a]
  | some u =>
    simp only [cutoff,a]
    split <;> simp [Moment.before_iff] at * <;> omega

theorem active_iff (s t) : running s t=true ↔
    s.start.through t=true ∧ t.earlier (cutoff .actual s)=true := by
  rw [early_iff]
  cases h : s.release <;> simp [running,h,Option.all,and_assoc]

def chronology (d : Defects) (arrival : Moment) (s : Suspension) (t : Moment) :=
  inResponse d arrival s && s.start.through t && s.release.all (fun r => s.start.earlier r)

theorem chronological (d a s t) : chronology d a s t=true ↔
    d.presented.through a=true ∧ a.earlier s.start=true ∧
    support .enumerated .now s.start s.grounds=.yes ∧ 0<s.duration ∧ s.duration≤7 ∧
    s.start.through t=true ∧ (∀ r, s.release=some r → s.start.earlier r=true) := by
  cases e : s.release <;> simp [chronology,inResponse_iff,Option.all,e,and_assoc]



def payable (v : EndView) (w : Effect) (d : Defects) (a : Moment)
    (s : Suspension) (t : Moment) (due received : Nat) :=
  if chronology d a s t && (refusal d).isEmpty then
    some (after ⟨d,a,a,cutoff v s,due,received⟩ t w .discovered)
  else none

theorem payable_iff (v w d a s t due paid n) :
    payable v w d a s t due paid=some (.pay n) ↔
    chronology d a s t=true ∧ refusal d=[] ∧ t.earlier (cutoff v s)=false ∧
    (w=.submitted ∨ d.deadline.earlier t=false) ∧ paid<due ∧ n=due-paid := by
  cases h : refusal d <;> cases k : chronology d a s t <;>
    simp [payable,h,k,pay_iff,List.isEmpty]

theorem actualWait (w d a s t due paid) (h : chronology d a s t=true) (u : refusal d=[]) :
    payable .actual w d a s t due paid=some .wait ↔ running s t=true := by
  have f := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).2
  rw [active_iff]
  cases e : t.earlier (cutoff .actual s) <;> simp [payable,h,u,f,e,after,List.isEmpty]
  repeat' first | split | exact nofun | contradiction

def early := {laterHold with release:=some ⟨39,1⟩}
def sum (v : EndView) (w : Effect) (t : Moment) (paid := 0) (s := early) :=
  payable v w (filing 5 false) ⟨33,5⟩ s t 17 paid

theorem readingEnd :
    sum .actual .submitted ⟨39,0⟩=some .wait ∧
    sum .actual .submitted ⟨39,1⟩=some (.pay 17) ∧
    sum .actual .submitted ⟨39,1⟩ 9=some (.pay 8) ∧
    sum .actual .submitted ⟨39,1⟩ 17=some .paid ∧
    sum .scheduled .submitted ⟨39,1⟩=some .wait ∧
    sum .actual .extinguished ⟨39,1⟩=some .ceased ∧
    sum .scheduled .submitted ⟨41,0⟩=some (.pay 17) ∧
    sum .actual .submitted ⟨41,0⟩ 0 {early with release:=some ⟨42,8⟩}=some (.pay 17) ∧
    sum .actual .submitted ⟨39,0⟩ 0 {early with release:=some ⟨33,6⟩}=none ∧
    sum .actual .submitted ⟨41,0⟩ 0 {early with duration:=8}=none ∧
    payable .actual .submitted (filing 5 true) ⟨33,5⟩ early ⟨39,1⟩ 17 0=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Pause
