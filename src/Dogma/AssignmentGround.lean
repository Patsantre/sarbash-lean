import Dogma.AssignmentCalendar
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers
open Cession

abbrev Finding := Except Gap (Except Refusal Evidence)
abbrev Actual := Except Gap (Except Refusal Verified.Outcome)



def basis (x : Docket) (v : Liability) (xs : List Accepted) (agreed : Bool) : Finding :=
  (prepare x).map fun a =>
    (exposure (policy x) x.controls a.1 x.instant x.known v xs agreed).map
      fun e => under e (pass x a.2)

def possible (x : Docket) : Finding := basis x .general [] true

def actual (x : Docket) (sent : Option (Item Statement)) : Option Actual :=
  sent.map (act x)

def Retained (x : Docket) (v : Liability) (xs : List Accepted) (agreed : Bool) :=
  v=.general ∨ ¬(agreed=true ∧ ∃ a∈xs,normalize a=named x.f)

theorem screened (e : Except Refusal Evidence) (b : Bool) :
    e.map (fun q => under q b)=.ok .yes ↔ b=true ∧ e=.ok .yes := by
  cases e <;> simp [Except.map,under_yes,and_comm]

theorem standard (x n f u s z) (h : prepare x=.ok (f,u)) :
    act x n=.ok (.ok (.posted s z)) ↔ pass x u=true ∧
      Verified.report (policy x) x.controls f n x.instant x.known=.ok (.posted s z) := by
  rw [act,h,Except.map,Except.ok.injEq,Window.screened]

theorem fault (x v xs agreed) :
    basis x v xs agreed=.ok (.ok .yes) ↔
      (∃ n s z, act x n=.ok (.ok (.posted s z))) ∧ Retained x v xs agreed := by
  cases h : prepare x with
  | error e => simp [basis,act,h,Except.map]
  | ok a =>
    obtain ⟨f,u⟩ := a
    have same : named f=named x.f := by
      rw [(sameFile _ _ _ ((prepared ..).mp h)).1];rfl
    rw [basis,h,Except.map,Except.ok.injEq,screened,riskAt]
    have cost : (v=.general ∨ ¬(agreed=true ∧ named f ∈ xs.map normalize)) ↔
        Retained x v xs agreed := by simp [same,List.mem_map,Retained]
    rw [cost]
    constructor
    · rintro ⟨k,⟨n,s,z,doc⟩,keep⟩
      exact ⟨⟨n,s,z,(standard _ _ _ _ _ _ h).mpr ⟨k,doc⟩⟩,keep⟩
    · rintro ⟨⟨n,s,z,act_⟩,keep⟩
      obtain ⟨k,doc⟩ := (standard _ _ _ _ _ _ h).mp act_
      exact ⟨k,⟨n,s,z,doc⟩,keep⟩

theorem possibility (x) :
    possible x=.ok (.ok .yes) ↔ ∃ n s z, Permitted x n s z := by
  simp only [possible,fault,authorized,Retained,true_or,and_true]

theorem actual_iff (x q s z) :
    actual x q=some (.ok (.ok (.posted s z))) ↔
    ∃ n, q=some n ∧ Permitted x n s z := by
  simp [actual,Option.map_eq_some,authorized]

theorem recourse (x v xs agreed) :
    basis x v xs agreed=.ok (.ok .yes) ↔
    possible x=.ok (.ok .yes) ∧ Retained x v xs agreed := by
  simp only [fault,possibility,authorized]

theorem independent (x : Docket) (q v xs agreed b) :
    let y := {x with f:={x.f with freeBefore:=b}}
    title y=title x ∧ actual y q=actual x q ∧ basis y v xs agreed=basis x v xs agreed := by
  cases q <;> exact ⟨rfl,rfl,rfl⟩

structure Result where
  acquired : Except Refusal Share
  opportunity : Finding
  response : Option Actual
  general : Finding
  allocated : List (Bool × Finding)
  deriving Repr



def inspect (x : Docket) (q : Option (Item Statement)) (xs : List Accepted) (ok : Evidence) : Result :=
  ⟨title x,possible x,actual x q,basis x .general xs true,
    ok.options.map fun b => (b,basis x .accepted xs b)⟩

theorem allocated (x q xs e b) :
    (b,.ok (.ok .yes)) ∈ (inspect x q xs e).allocated ↔
      e.allows b=true ∧ possible x=.ok (.ok .yes) ∧
        ¬(b=true ∧ ∃ a∈xs, normalize a=named x.f) := by
  simp only [inspect,List.mem_map,Prod.mk.injEq,Evidence.option_iff,recourse,Retained]
  constructor
  · rintro ⟨_,p,rfl,k,h⟩
    exact ⟨p,k,h.resolve_left (by decide)⟩
  · rintro ⟨p,k,h⟩; exact ⟨b,p,rfl,k,.inr h⟩

theorem actualTitle (x q xs e s z)
    (h : (inspect x q xs e).response=some (.ok (.ok (.posted s z)))) :
    (inspect x q xs e).acquired=.ok s ∧
    (inspect x q xs e).opportunity=.ok (.ok .yes) ∧
    (inspect x q xs e).general=.ok (.ok .yes) := by
  obtain ⟨n,_,proof⟩ := (actual_iff ..).mp h
  have available := (possibility x).mpr ⟨n,s,z,proof⟩
  exact ⟨(sameTitle _ _ _ _ ((authorized ..).mpr proof)).1,available,
    (recourse ..).mpr ⟨available,.inl rfl⟩⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers
