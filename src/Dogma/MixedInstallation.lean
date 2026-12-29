import Dogma.MixedPatrol
import Dogma.MixedCertain



set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Lamps.Staff

inductive Entry where
  | direct (y : Item Delivery)
  | worker (a : Actors.Action) (known : Moment)
  deriving Repr, DecidableEq
def item : Entry → Item Delivery
  | .direct y => y
  | .worker a _ => a.happened
def marked (b : Bond) (a : Actors.Action) : Item Delivery :=
  {a.happened with what:={a.happened.what with giver:=Actor.actor [a.office] b a.happened}}
def output (x : Case) : Entry → Item Delivery
  | .direct y => y
  | .worker a _ => marked x.lights a
def usable (x : Case) : Entry → Bool
  | .direct y => attributed x y
  | .worker a d =>
    a.happened.time.through d && d.through x.hearing &&
    x.jobs.kind a.happened.what.giver==Actors.Tasks.PersonKind.human && Actors.imputed x.lights a==.yes

def Valid (x : Case) : Entry → Prop
  | .direct y =>
    y.deal=x.lights.deal → y.what.forKey=x.lights.key → y.what.giver=x.lights.debtor
  | .worker a d =>
    a.happened.time.through d=true ∧ d.through x.hearing=true ∧
    x.jobs.kind a.happened.what.giver=.human ∧
    Actor.Service a.office x.lights a.happened ∧ Actors.substantial x.lights=true ∧
    a.status=.yes ∧ a.atWork=.yes

theorem valid (x e) : usable x e=true ↔ Valid x e := by
  cases e <;> simp [usable,Valid,attributed_iff,Actors.act,and_assoc]
theorem same (x e) :
    (output x e).uid=(item e).uid ∧ (output x e).time=(item e).time ∧
    (output x e).deal=(item e).deal ∧ (output x e).what.forKey=(item e).what.forKey ∧
    (output x e).what.recipient=(item e).what.recipient ∧
    (output x e).what.object=(item e).what.object ∧ (output x e).what.units=(item e).what.units := by
  cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem own (x a d) (h : usable x (.worker a d)=true) :
    (marked x.lights a).what.giver=x.lights.debtor ∧
    (Qualifies x.lights (marked x.lights a) ↔ x.lights.conduct=.doAct ∧
      a.happened.what.recipient=x.lights.creditor ∧ a.happened.what.object=x.lights.object ∧
      0<a.happened.what.units) := by
  obtain ⟨_,_,_,w,_⟩ := (valid ..).mp h
  have p := (Actor.own_act [a.office] x.lights a.happened).mpr
    (.inr ⟨a.office,by simp,w⟩)
  obtain ⟨_,_,u,i,k,f,_⟩ := w
  exact ⟨p,by simp [←direct_iff,Bond.direct,marked,p,i,u,f,k,and_assoc]⟩

def seen (x : Case) (es : List Entry) := es.filter (fun e => (item e).time.through x.hearing)
def file (x : Case) (es : List Entry) : Case := {x with installed:=(seen x es).map (output x)}
def confirmed (x : Case) (es : List Entry) (full : Evidence) :=
  full==.yes && x.installed.isEmpty && (seen x es).all (usable x)
def Ready (x : Case) (es : List Entry) (full : Evidence) :=
  full=.yes ∧ x.installed=[] ∧ ∀ e∈es,(item e).time.through x.hearing=true → Valid x e

theorem ready (x es f) : confirmed x es f=true ↔ Ready x es f := by
  have empty (ys : List (Item Delivery)) : ys.isEmpty=true ↔ ys=[] := by
    cases ys <;> simp [List.isEmpty]
  simp [confirmed,Ready,empty,seen,List.all_eq_true,List.mem_filter,valid,and_assoc]

def claim (x es f s n t ys) :=
  if confirmed x es f then Lamps.ask (file x es) s n t ys else []

theorem receipt (x es f s n t ys b q z) :
    (b,q,z)∈claim x es f s n t ys ↔ Ready x es f ∧ (b,q,z)∈Lamps.ask (file x es) s n t ys := by
  cases h : confirmed x es f <;> simp [claim,←ready,h]

theorem lit (x es f s n t ys b q z) (h : (b,q,z)∈claim x es f s n t ys)
    (a d) (g : Entry.worker a d ∈ seen x es)
    (o : a.happened.time.through x.file.breach.event=true)
    (i : x.lights.conduct=.doAct ∧ a.happened.what.recipient=x.lights.creditor ∧
      a.happened.what.object=x.lights.object ∧ 0<a.happened.what.units) :
    q.jointAct≠.must := by
  obtain ⟨r,w⟩ := (receipt ..).mp h
  have u := List.mem_filter.mp g
  have p := (valid ..).mpr (r.2.2 _ u.1 u.2)
  obtain ⟨_,_,_,_,k,_⟩ := (court ..).mp w
  intro m
  have no := ((jointCause _ _ _ k).mp m).1.2
  exact no (marked x.lights a) (List.mem_map.mpr ⟨_,g,rfl⟩) o ((own _ _ _ p).2.mpr i)
end Dogma.Redress.Shared.Division.Lamps.Staff
