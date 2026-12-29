import Dogma.EdictOpen
import Dogma.Astreinte
import Dogma.EdictRisk



set_option autoImplicit false
namespace Dogma.Edict.Passage.License
open Redress.Nature
open Redress.Delay (openAt)
structure Reading where
  reason : Result
  inKind : Bool
  order : Bool
  fine : Bool
  deriving Repr, DecidableEq

def ready (j : Judgment) (s : Schedule) (xs : List Trip) :=
  let b := j.suit.obligation
  b.units == 1 && Picture.surveyed s && accept b j.suit.due s xs &&
    openAt (calendar b j.suit.due (tape xs)) 0 j.date

def cause (complete : Bool) (r : Result) :=
  if r == .closed && !complete then Result.causeOpen else r

def decideSuit (v : Policy) (c : Criterion) (j : Judgment) (r : Result) (full : Bool) : Reading :=
  let j' := {j with suit:={j.suit with possible:=r == .canShip}}
  ⟨cause full r, admits v j'.suit j'.date, ordered v j', Redress.Nature.authorized v c j'⟩

def review (v : Policy) (c : Criterion) (j : Judgment) (s : Schedule)
    (xs : List Trip) (full : Bool) :=
  let r := state s j.suit.obligation j.date 0
  if ready j s xs && r != Result.needFacts then some (decideSuit v c j r full) else none

theorem answer (v c j s xs full a) : review v c j s xs full=some a ↔
    ready j s xs=true ∧ state s j.suit.obligation j.date 0 ≠ .needFacts ∧
    decideSuit v c j (state s j.suit.obligation j.date 0) full=a := by
  simp [review,and_assoc]

theorem blocked (v c j s xs full) (h : ready j s xs=true)
    (u : view s j.suit.obligation j.date 0=.restricted) :
    review v c j s xs full=some
      ⟨cause full (reason s j.suit.obligation j.date 0),false,false,false⟩ := by
  apply (answer ..).mpr
  refine ⟨h,?_⟩
  simp only [state,u,reason]
  repeat' first | split | simp [decideSuit,admits,ordered,Redress.Nature.authorized]

theorem legal (v c j s xs full a) (h : review v c j s xs full=some a)
    (u : a.inKind=true ∨ a.order=true ∨ a.fine=true) :
    known s=true ∧ ∃ x ∈ s.paths, physical j.suit.obligation x=true ∧
      ∀ g ∈ s.acts, covers j.suit.obligation j.date 0 g=true → bars g x=false := by
  obtain ⟨_,_,rfl⟩ := (answer ..).mp h
  apply (legal_iff ..).mp
  apply (mayShip ..).mp
  cases r : state s j.suit.obligation j.date 0 <;>
    simp [r,decideSuit,admits,ordered,Redress.Nature.authorized] at u ⊢

theorem unknown (v c j s xs full)
    (u : view s j.suit.obligation j.date 0=.missing) :
    review v c j s xs full=none := by
  simp [review,state,u]

theorem one (v c j s xs full a) (h : review v c j s xs full=some a) :
    j.suit.obligation.units=1 ∧
    openAt (calendar j.suit.obligation j.suit.due (tape xs)) 0 j.date=true ∧
    (a.inKind=true ↔ view s j.suit.obligation j.date 0=.legal ∧
      Eligible v {j.suit with possible:=true} j.date) := by
  obtain ⟨p,_,rfl⟩ := (answer ..).mp h
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at p
  refine ⟨p.1.1.1,p.2,?_⟩
  rw [←mayShip,←admits_iff]
  cases state s j.suit.obligation j.date 0 <;> simp [decideSuit,admits]
theorem single (s : Schedule) (b t i g) (z : s.acts=[g])
    (no : view s b t i=.restricted) :
    oneCause s b t i g=true ∧ reaches .inForce b g s.paths t=true := by
  cases k : known s <;> simp only [view,k,Bool.false_eq_true,if_false,if_true] at no
  rw [z,Edict.denial] at no
  obtain ⟨blockedAll,_,x,w,p⟩ := no
  simp at blockedAll
  obtain ⟨coversX,barsX⟩ := blockedAll x w p
  have h : noExit b g s.paths=true := by
    simp only [noExit,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true]
    refine ⟨⟨x,w,p⟩,?_⟩
    rw [←Bool.not_eq_true,List.any_eq_true]
    rintro ⟨y,ys,yp⟩
    have a := (Bool.and_eq_true ..).mp yp
    simp [(blockedAll y ys a.1).2] at a
  constructor
  · simp only [oneCause,coversX,Bool.and_eq_true,List.any_eq_true]
    exact ⟨True.intro,x,w,p,barsX⟩
  have a := ((Bool.and_eq_true ..).mp coversX).1
  simp at a
  simp [reaches,h,a.1.1.1,a.1.1.2,a.1.2,a.2]



theorem joint (v c) (j : Judgment) (s : Schedule) (xs full) (a : Risk.Case) (u : Redress.Delay.Onset) (w : Risk.Reading)
    (z : s.acts=[a.ban]) (paths : s.paths=a.options) (why : s.wrongs=a.motives)
    (bond : j.suit.obligation=a.calendar.debt) (date : j.date=a.ban.starts)
    (_first : a.index=0) (seen : Risk.affected a=true) (ok : ready j s xs=true)
    (no : view s j.suit.obligation j.date 0=.restricted) :
    (review v c j s xs full=some ⟨.retained,false,false,false⟩ ∧
      Risk.barrier a=.retained ∧ Risk.result w u a=true) ↔
      ∃ m ∈ a.motives, Responsible .debtor a.ban m := by
  obtain ⟨ca,bar⟩ := single _ _ _ _ _ z no
  rw [paths,bond,date] at bar
  constructor
  · intro h
    exact ((debtorCause ..).mp h.2.1).2
  intro h
  have own := (source ..).mpr h
  have kept : Risk.barrier a=.retained :=
    (debtorCause ..).mpr ⟨(reach ..).mp bar,h⟩
  refine ⟨?_,kept,(Risk.liability ..).mpr ⟨seen,Or.inl kept⟩⟩
  rw [blocked v c j s xs full ok no]
  have res : responsible s a.ban=true := by rw [responsible,why,own]
  simp [reason,z,ca,res,cause]
end Dogma.Edict.Passage.License
