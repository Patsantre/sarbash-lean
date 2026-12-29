import Dogma.EdictTogether
set_option autoImplicit false
namespace Dogma.Edict.Passage
open Personal.End (count)
open Redress.Delay (openAt)



structure Schedule where
  acts : List Order
  paths : List Way
  allActs : Bool
  allPaths : Bool
  wrongs : List Trigger
  deriving DecidableEq

def known (s : Schedule) :=
  s.allActs && s.acts.all fun g =>
    valid g && s.acts.all fun f => f.id != g.id || f == g

def Picture.surveyed (s : Schedule) :=
  known s && s.paths.all fun x => !x.promised || x.action.legal

def view (s : Schedule) (b : Bond) (t : Moment) (i : Nat) :=
  if known s then access b t i s.acts s.paths s.allPaths else Access.missing

theorem legal_iff (s b t i) : view s b t i=.legal ↔ known s=true ∧
    ∃ x ∈ s.paths, physical b x=true ∧
      ∀ g ∈ s.acts, covers b t i g=true → bars g x=false := by
  have ex : (available b t i s.acts s.paths).isEmpty=false ↔
      ∃ x ∈ s.paths, physical b x=true ∧
        ∀ g ∈ s.acts, covers b t i g=true → bars g x=false := by
    simp only [←jointly]
    cases available b t i s.acts s.paths with
    | nil => simp [List.isEmpty]
    | cons x xs => exact ⟨fun _ => ⟨x,List.mem_cons_self _ _⟩,fun _ => rfl⟩
  rw [←ex]
  unfold view access
  repeat' split <;> simp_all

inductive Result where
  | canShip | closed | retained | causeOpen | physicalGap | needFacts
  deriving Repr, DecidableEq

def responsible (s : Schedule) (g : Order) := s.wrongs.any (causes .debtor g)
def oneCause (s : Schedule) (b : Bond) (t : Moment) (i : Nat) (g : Order) :=
  covers b t i g && s.paths.any fun w => physical b w && bars g w

def reason (s : Schedule) (b : Bond) (t : Moment) (i : Nat) :=
  let gs := s.acts.filter (oneCause s b t i)
  if gs.all (responsible s) then Result.retained
  else if gs.any (responsible s) then .causeOpen else .closed

def state (s : Schedule) (b : Bond) (t : Moment) (i : Nat) :=
  match view s b t i with
  | .legal => Result.canShip
  | .unavailable => .physicalGap
  | .missing => .needFacts
  | .restricted => reason s b t i

theorem closed_iff (s b t i) :
    state s b t i=.closed ↔ known s=true ∧
      ((∀ x ∈ s.paths, physical b x=true → ∃ g ∈ s.acts,
          covers b t i g=true ∧ bars g x=true) ∧
        s.allPaths=true ∧ ∃ x ∈ s.paths,physical b x=true) ∧
      reason s b t i=.closed := by
  rw [←denial]
  cases k : known s
  · simp [state,view,k]
  cases h : access b t i s.acts s.paths s.allPaths <;> simp [state,view,k,h]

theorem mayShip (s b t i) :
    state s b t i=.canShip ↔ view s b t i=.legal := by
  cases k : view s b t i <;> simp [state,k]
  simp only [reason]
  repeat' first | split | decide

structure Trip where
  send : Item Shipment
  path : Way
  deriving DecidableEq, Repr

def tape (xs : List Trip) := xs.map Trip.send
def past (xs : List Trip) (t : Moment) := (tape xs).filter (fun z => z.time.earlier t)
def permitted (b : Bond) (d : Moment) (s : Schedule) (xs : List Trip) (p : Trip) :=
  let m := p.send.time
  tied b p.send && known s &&
    p.send.what.part.members.all fun i =>
      openAt (calendar b d (past xs m)) i m && decide (p.path ∈ available b m i s.acts s.paths)

def accept (b : Bond) (d : Moment) (s : Schedule) (xs : List Trip) :=
  Trace.ordered (tape xs) && xs.all (permitted b d s xs)

theorem accept_iff (b d s xs) :
    accept b d s xs=true ↔ Trace.Admissible (tape xs) ∧
      ∀ p ∈ xs, tied b p.send=true ∧ known s=true ∧
        ∀ i, p.send.what.part.lo≤i → i<p.send.what.part.hi →
          openAt (calendar b d (past xs p.send.time)) i p.send.time=true ∧
          p.path ∈ s.paths ∧ physical b p.path=true ∧
            ∀ g ∈ s.acts, covers b p.send.time i g=true → bars g p.path=false := by
  simp only [accept,permitted,Trace.ordered_iff,List.all_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,Redress.Delay.part,and_imp,and_assoc,jointly]

theorem noBlockedTrip (b d s xs) (h : accept b d s xs=true)
    (p) (hp : p ∈ xs) (i) (l : p.send.what.part.lo≤i) (u : i<p.send.what.part.hi) :
    state s b p.send.time i=.canShip := by
  obtain ⟨_,k,w⟩ := ((accept_iff ..).mp h).2 p hp
  rw [mayShip,legal_iff]
  exact ⟨k,p.path,(w i l u).2⟩

theorem noReuse (b d s xs) (h : accept b d s xs=true) :
    acceptable b d (fun _ => []) (tape xs)=true := by
  obtain ⟨order,scope⟩ := (accept_iff ..).mp h
  apply (shipped ..).mpr
  refine ⟨order,?_⟩
  intro z hz
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hz
  obtain ⟨e,_,w⟩ := scope p mem
  refine ⟨e,?_⟩
  intro i l m
  rw [unit,Bool.and_eq_true]
  exact ⟨(w i l m).1,rfl⟩

def units (b : Bond) (d : Moment) (s : Schedule) (xs : List Trip) (t : Moment) (r : Result) :=
  count (fun i => openAt (calendar b d (tape xs)) i t && state s b t i == r) b.units

def report (b : Bond) (d : Moment) (s : Schedule) (xs : List Trip) (t : Moment) :=
  if Picture.surveyed s && accept b d s xs then
    let n := units b d s xs t
    some (n .canShip,n .closed,n .retained,n .causeOpen,n .needFacts,n .physicalGap)
  else none
theorem sumParts (f : Nat → Bool) (g : Nat → Result) (n : Nat) :
    let m := fun r => count (fun i => f i && g i == r) n
    m .canShip+m .closed+m .retained+m .causeOpen+m .needFacts+m .physicalGap=count f n := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n h =>
    cases x : f n
    · simp only [count,x,Bool.false_and,Bool.false_eq_true,if_false,Nat.add_zero]; exact h
    · cases u : g n <;> simp [count,x,u] <;> omega

theorem total (b d s xs t) :
    let n := units b d s xs t
    n .canShip+n .closed+n .retained+n .causeOpen+n .needFacts+n .physicalGap =
      count (fun i => openAt (calendar b d (tape xs)) i t) b.units :=
  sumParts _ _ _

namespace Tests
open Export
def both : Schedule := ⟨[order,inland],[route,via],true,true,[]⟩
def divided : Schedule := {both with acts:=[{order with scope:=⟨2,4⟩},
    {inland with scope:=⟨4,6⟩}]}
def run (s : Schedule) (xs : List Trip := []) := report goods (day 9) s xs (day 13)
def trip (n a b : Nat) (w : Way) : Trip := ⟨shipment n a b,w⟩
theorem together :
    run both=some (6,4,0,0,0,0) ∧
    run {both with acts:=[order,inland,inland]}=some (6,4,0,0,0,0) ∧
    run {both with allPaths:=false}=some (6,0,0,0,4,0) ∧
    run {both with allActs:=false}=none ∧
    run {both with paths:=[route,via,{via with area:=9}]}=some (10,0,0,0,0,0) ∧
    run {both with wrongs:=[complaint]}=some (6,0,0,4,0,0) ∧
    run {both with wrongs:=[complaint,{complaint with concerns:=42}]}=some (6,0,4,0,0,0) ∧
    run both [trip 11 2 6 route]=none ∧ run both [trip 11 2 6 via]=none ∧
    run {both with acts:=[order]} [trip 11 2 6 via]=some (6,0,0,0,0,0) ∧
    run both [trip 9 2 6 route]=some (6,0,0,0,0,0) ∧
    run both [trip 11 0 2 via,trip 12 1 2 route]=none ∧
    run divided=some (10,0,0,0,0,0) ∧
    run divided [trip 11 2 6 route]=none ∧ run divided [trip 11 2 6 via]=none ∧
    run divided [trip 11 2 4 via,trip 12 4 6 route]=some (6,0,0,0,0,0) ∧
    run both [trip 11 0 2 {route with area:=9}]=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Edict.Passage
