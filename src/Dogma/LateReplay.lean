import Dogma.LateEffect
set_option autoImplicit false
namespace Dogma.Redress.Delay.Register.Schedule

theorem clip (es : List Request) (t s : Moment) (h : t.through s) :
    (es.filter fun a => a.time.through s).filter (fun a => a.time.through t)=
      es.filter (fun a => a.time.through t) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases u : e.time.through s
    · simp [List.filter,u,ih]
    have v : e.time.through t ≠ true := by
      intro a
      apply u
      rw [Moment.through_iff] at a h ⊢
      omega
    simp [List.filter,u,v,ih]

theorem lastVisible (before : List Request) (e : Request) (rest : List Request)
    (ok : Trace.Admissible (before++e::rest)) :
    (before++e::rest).filter (fun a => a.time.through e.time)=before++[e] := by
  induction before with
  | nil =>
    cases ok with
    | cons _ _ _ sep =>
      have z : rest.filter (fun a => a.time.through e.time)=[] := by
        apply List.filter_eq_nil.mpr
        intro b hb
        have t := (sep b hb).2
        simp only [Moment.through_iff]
        omega
      have h : e.time.through e.time := by simp [Moment.through]
      simp [List.filter,h,z]
  | cons a as ih =>
    cases ok with
    | cons _ _ tail sep =>
      have p := (sep e (Joint.append.mpr (.inr (List.mem_cons_self ..)))).2
      have q : a.time.through e.time := by rw [Moment.through_iff]; omega
      simp [List.filter,q,ih tail]



theorem replay (v : Test) (m xs c es u bs)
    (ok : showAt .onRequest m xs c es=some (u,bs)) (b) (row : b ∈ bs) :
    ∃ e ∈ visible m es, ∃ u' bs',
    showAt v {m with cut:=e.time} xs c es=some (u',bs') ∧ b ∈ bs' := by
  obtain ⟨l,e,r,eq,y,h,_,prior⟩ := fileDate _ _ _ _ _ _ ok b row
  have mem : e ∈ visible m es := by
    rw [eq]; exact Joint.append.mpr (.inr (List.mem_cons_self ..))
  have ord := ((answer ..).mp ok).1
  have first : visible {m with cut:=e.time} es=
      (visible m es).filter (fun a => a.time.through e.time) :=
    (clip _ _ _ (List.mem_filter.mp mem).2).symm
  have valid : Trace.Admissible (visible {m with cut:=e.time} es) := by
    rw [first]; exact Trace.ordered_subset ord _
  have shape : visible {m with cut:=e.time} es=l++e::[] := by
    rw [first,eq]; rw [eq] at ord; exact lastVisible l e r ord
  refine ⟨e,mem,_,_, (answer ..).mpr ⟨valid,rfl,rfl⟩,?_⟩
  rw [member,allItems_iff]
  refine ⟨l,e,[],shape,y,h,(due_iff ..).mp prior,?_⟩
  intro _
  change Supports (after {m with cut:=y.time} c l) {m with cut:=y.time} y b
  rw [(oneLetter _ _ _ h).2.2.1]
  exact (due_iff ..).mp prior

namespace Trials
open Fault.Trials (day)
open Cases

def learnt (r : Request) (d : Nat) :=
  {r with what:={r.what with lost:={r.what.lost with observed:=day d}}}
def threeDates (l d) := seeAt .onRequest {matter with link:=l,cut:=day d}
    [] [learnt firstLater 10,learnt middleAll 9,lastNow]

theorem notContinuous (l : Link) :
    threeDates l 8=some (1,[10]) ∧ threeDates l 9=some (0,[]) ∧
    threeDates l 10=some (0,[10]) := by
  cases l <;> repeat' first | apply And.intro | rfl

def oneStep := {laterFile with link:=.notice,papers:=[damage,{second with known:=⟨8,1⟩}]}

theorem samePosition :
    seeAt .onRequest {laterFile with link:=.notice} [(21,8)] [changed 8]=some (1,[40,10]) ∧
    seeAt .onRequest oneStep [(21,8)] [changed 8]=some (1,[40]) ∧
    seeAt .now oneStep [(21,8)] [changed 8]=some (1,[40,10]) := by
  repeat' first | apply And.intro | rfl
end Trials

end Dogma.Redress.Delay.Register.Schedule
