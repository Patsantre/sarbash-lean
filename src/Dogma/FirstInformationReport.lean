import Dogma.FirstInformation
import Dogma.CessionOutcomes




set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation
open Dogma.Cession.Mail.Outcomes (distinct retains)

def proper (r : Reading) (d : Docket) :=
  valid r d.file && coherent d && d.complete==.yes

def Proper (r : Reading) (d : Docket) :=
  Fit r d.file ∧ coherent d=true ∧ d.complete=.yes

theorem proper_iff (r d) : proper r d=true ↔ Proper r d := by
  simp [proper,Proper,fit_iff,and_assoc]

structure Result where
  duty : State
  deadline : Option Moment
  action : Option Performance
  deriving DecidableEq, Repr

def answer (r : Reading) (d : Docket) (v : View) (f : Limit) (dt : Option Moment) : Result :=
  if reasons r d.file d.file.source.cut then
    match dt with
    | none => ⟨.notShown,none,none⟩
    | some t =>
      let b := (f t).filter (t.through ·)
      ⟨.duty t,b,b.map (status r d v)⟩
  else ⟨.stillOpen,none,none⟩

def outcomes (r : Reading) (d : Docket) (v : View) (f : Limit) :=
  distinct ((datesFor (pool r d)).map (answer r d v f))
def inspect (r : Reading) (d : Docket) (v : View) (f : Limit) :=
  if proper r d then some (outcomes r d v f) else none

def Responds (r : Reading) (d : Docket) (v : View) (f : Limit) (z : Result) :=
  ∃ us, inspect r d v f=some us ∧ z∈us

theorem replies (r d v f z) :
    Responds r d v f z ↔ Proper r d ∧ ∃ w, Possible (pool r d) w ∧
      answer r d v f (first (pool r d) w)=z := by
  constructor
  · rintro ⟨us,h,m⟩
    unfold inspect at h
    split at h
    · next ok =>
      obtain rfl := Option.some.inj h
      rw [outcomes,retains,List.mem_map] at m
      obtain ⟨b,q,y⟩ := m
      obtain ⟨w,g,rfl⟩ := (complete ..).mp q
      exact ⟨(proper_iff ..).mp ok,w,g,y⟩
    · contradiction
  · rintro ⟨valid,w,g,h⟩
    refine ⟨_,if_pos ((proper_iff ..).mpr valid),?_⟩
    rw [outcomes,retains,List.mem_map]
    exact ⟨_,(complete ..).mpr ⟨w,g,rfl⟩,h⟩

theorem noAnswer (r d v f) : inspect r d v f=none ↔ ¬Proper r d := by
  simp [inspect,←proper_iff]

theorem impossible (r d v f) :
    inspect r d v f=some [] ↔ Proper r d ∧ ¬∃ w, Possible (pool r d) w := by
  constructor
  · intro k
    have a : Proper r d := by
      apply Classical.byContradiction
      intro h
      rw [(noAnswer ..).mpr h] at k
      contradiction
    refine ⟨a,?_⟩
    rintro ⟨w,g⟩
    obtain ⟨us,eq,m⟩ := (replies r d v f (answer r d v f (first (pool r d) w))).mpr
      ⟨a,w,g,rfl⟩
    have n := Option.some.inj (eq.symm.trans k)
    rw [n] at m
    contradiction
  · rintro ⟨a,b⟩
    cases h : inspect r d v f with
    | none => exact ((noAnswer ..).mp h a).elim
    | some us =>
      cases us with
      | nil => rfl
      | cons u xs =>
        obtain ⟨_,w,m,_⟩ := (replies r d v f u).mp ⟨_,h,.head _⟩
        exact (b ⟨w,m⟩).elim

def FirstAt (r : Reading) (d : Docket) (w : World) (t : Moment) :=
  Point (pool r d) w t ∧ ∀ u, Point (pool r d) w u → t.through u=true

theorem duty (r d v f t) :
    (∃ b a, Responds r d v f ⟨.duty t,b,a⟩) ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      ∃ w, Possible (pool r d) w ∧ FirstAt r d w t := by
  simp only [replies,FirstAt,←first_iff,←reasons_iff]
  constructor
  · rintro ⟨b,a,g,w,k,m⟩
    cases e : reasons r d.file d.file.source.cut with
    | false => simp [answer,e] at m
    | true =>
      cases z : first (pool r d) w with
      | none => simp [answer,e,z] at m
      | some u =>
        simp [answer,e,z] at m
        exact ⟨g,rfl,w,k,z.trans (congrArg some m.1)⟩
  · rintro ⟨g,e,w,k,q⟩
    let deadline := (f t).filter (t.through ·)
    exact ⟨deadline,deadline.map (status r d v),g,w,k,by rw [q,answer,if_pos e]⟩

theorem decided (r d v f t b a) :
    Responds r d v f ⟨.duty t,some b,some a⟩ ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      (∃ w, Possible (pool r d) w ∧ FirstAt r d w t) ∧
      f t=some b ∧ t.through b=true ∧ status r d v b=a := by
  simp only [replies,FirstAt,←first_iff,←reasons_iff]
  constructor
  · rintro ⟨g,w,k,m⟩
    cases e : reasons r d.file d.file.source.cut with
    | false => simp [answer,e] at m
    | true =>
      cases z : first (pool r d) w with
      | none => simp [answer,e,z] at m
      | some u =>
        have l : u=t := by simpa [answer,e,z] using congrArg Result.duty m
        subst u
        cases p : f t with
        | none => simp [answer,e,z,p,Option.filter] at m
        | some c =>
          cases j : t.through c <;> simp [answer,e,z,p,j,Option.filter] at m
          obtain ⟨rfl,rfl⟩ := m
          exact ⟨g,rfl,⟨w,k,z⟩,rfl,j,rfl⟩
  · rintro ⟨g,e,⟨w,k,q⟩,p,j,rfl⟩
    exact ⟨g,w,k,by simp [answer,e,q,p,Option.filter,j]⟩

end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation
