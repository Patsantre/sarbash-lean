import Dogma.GuaranteeInspection



set_option autoImplicit false
namespace Dogma.Guarantee.Review.Principal
open Guarantee.Call
open Obligations.IndependentGuarantee.Presentation
deriving instance DecidableEq for Annex, Packet, Filing
inductive View where | actual | equivalent deriving DecidableEq
inductive Status where
  | wrong | pending | uncertain | arrived (atTime : Moment)
  deriving DecidableEq, Repr

def receivedBy (v : View) (g : Undertaking) (cut : Moment) (id : Key) (x : Letter) :=
  if x.guarantee != g.id || x.demand != id || x.fromParty != g.parties.named ||
     x.toParty != g.parties.guarantor || !g.issued.through (point x.sent) then Status.wrong
  else
    match x.arrival (.atMoment ⟨cut.day,cut.pos⟩) with
    | .error _ => .wrong
    | .ok .waiting => .pending
    | .ok .unknown => .uncertain
    | .ok (.atTime u) =>
      if v=.equivalent ∨ x.delivery=.received u then .arrived (point u) else .uncertain

def Delivered (v : View) (g : Undertaking) (cut : Moment) (id : Key) (x : Letter) (a : Moment) :=
  x.guarantee=g.id ∧ x.demand=id ∧ x.fromParty=g.parties.named ∧
  x.toParty=g.parties.guarantor ∧ g.issued.through (point x.sent)=true ∧
  ∃ u, x.arrival (.atMoment ⟨cut.day,cut.pos⟩)=.ok (.atTime u) ∧
    (v=.equivalent ∨ x.delivery=.received u) ∧ point u=a

theorem delivered_iff (v g cut id x a) : receivedBy v g cut id x=.arrived a ↔
    Delivered v g cut id x a := by
  unfold receivedBy Delivered
  split
  · rename_i h
    simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at h
    constructor
    · intro z;cases z
    · rintro ⟨m,n,p,r,t,_⟩;simp [m,n,p,r,t] at h
  · rename_i h
    simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true',not_or,Decidable.not_not] at h
    have t : g.issued.through (point x.sent)=true := by
      cases e : g.issued.through (point x.sent) with
      | true => rfl
      | false => exact False.elim (h.2 e)
    simp only [h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,t,true_and]
    cases x.arrival (.atMoment ⟨cut.day,cut.pos⟩) with
    | error _ => simp
    | ok z =>
      cases z with
      | waiting | unknown => simp
      | atTime u => simp;split <;> simp_all

def arrival (v : View) (g : Undertaking) (cut : Moment) (id : Key) (x : Letter) :=
  if (point x.sent).through cut then receivedBy v g cut id x else .pending
def Received (v : View) (g : Undertaking) (cut : Moment) (id : Key) (x : Letter) (a : Moment) :=
  (point x.sent).through cut=true ∧ Delivered v g cut id x a

theorem arrival_iff (v g cut id x a) : arrival v g cut id x=.arrived a ↔
    Received v g cut id x a := by
  cases e : (point x.sent).through cut <;> simp [arrival,Received,e,delivered_iff]



def indexed {α : Type} : List α → Nat → List (Nat × α)
  | [],_ => []
  | x::xs,i => (i,x)::indexed xs (i+1)

theorem indexed_iff {α : Type} (xs : List α) (i k : Nat) (x : α) :
    (k,x) ∈ indexed xs i ↔ ∃ n, xs.get? n=some x ∧ k=i+n := by
  induction xs generalizing i with
  | nil => simp [indexed]
  | cons y ys ih =>
    simp only [indexed,List.mem_cons,Prod.mk.injEq,ih]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨n,m,t⟩)
      · exact ⟨0,rfl,rfl⟩
      · exact ⟨n+1,m,by omega⟩
    · rintro ⟨_|n,m,t⟩
      · exact .inl ⟨t,Option.some.inj m.symm⟩
      · exact .inr ⟨n,m,by omega⟩

def leaves (i : Nat) (p : Letter) (a : Moment) : List Duty :=
  (indexed p.annexes 0).map fun u => ⟨.annex i u.1,a⟩

theorem leaves_iff (i p a d) : d ∈ leaves i p a ↔
    ∃ j x, p.annexes.get? j=some x ∧ d=⟨.annex i j,a⟩ := by
  rw [leaves,List.mem_map]
  constructor
  · rintro ⟨⟨k,x⟩,g,rfl⟩
    obtain ⟨j,u,t⟩ := (indexed_iff ..).mp g
    rw [Nat.zero_add] at t;subst k
    exact ⟨j,x,u,rfl⟩
  · rintro ⟨j,x,u,rfl⟩
    exact ⟨(j,x),(indexed_iff ..).mpr ⟨j,u,by omega⟩,rfl⟩

def after (v : View) (g : Undertaking) (cut : Moment) (id : Key) (r : Moment)
    (it : Nat × Letter) : List Duty :=
  match arrival v g cut id it.2 with
  | .arrived a =>
    if it.2.accompaniesRequest==some true then
      leaves it.1 it.2 (if r.through a then a else r)
    else []
  | _ => []

def list (v : View) (g : Undertaking) (cut : Moment) (f : Request) (r : Moment) : List Duty :=
  ⟨.notify,r⟩ :: ⟨.copy,r⟩ :: (leaves 0 f.main r ++
    (indexed f.additions 1).bind (after v g cut f.main.demand r))

def tasks (v : View) (g : Undertaking) (cut : Moment) (f : Request) : Option (List Duty) :=
  match arrival v g cut f.main.demand f.main with
  | .arrived r => some (list v g cut f r)
  | _ => none

theorem trigger (v g cut f ds) : tasks v g cut f=some ds ↔
    ∃ r, Received v g cut f.main.demand f.main r ∧ list v g cut f r=ds := by
  simp only [tasks,←arrival_iff]
  cases arrival v g cut f.main.demand f.main <;> simp

theorem associated (v g cut id r i p d) : d ∈ after v g cut id r (i,p) ↔
    ∃ t, Received v g cut id p t ∧ p.accompaniesRequest=some true ∧
      ∃ j x, p.annexes.get? j=some x ∧ d=⟨.annex i j,if r.through t then t else r⟩ := by
  simp only [after,←arrival_iff]
  cases arrival v g cut id p <;> simp
  split <;> simp_all [leaves_iff]

theorem allTasks (v g cut f r d) : d ∈ list v g cut f r ↔
    d=⟨.notify,r⟩ ∨ d=⟨.copy,r⟩ ∨
    (∃ j x, f.main.annexes.get? j=some x ∧ d=⟨.annex 0 j,r⟩) ∨
    ∃ k p t, f.additions.get? k=some p ∧ Received v g cut f.main.demand p t ∧
      p.accompaniesRequest=some true ∧
      ∃ j x, p.annexes.get? j=some x ∧ d=⟨.annex (1+k) j,if r.through t then t else r⟩ := by
  simp only [list,List.mem_cons,Joint.append,leaves_iff,Joint.collect]
  apply or_congr_right;apply or_congr_right;apply or_congr_right
  constructor
  · rintro ⟨⟨i,p⟩,g,m⟩
    obtain ⟨k,x,rfl⟩ := (indexed_iff ..).mp g
    obtain ⟨t,d,b,j⟩ := (associated ..).mp m
    exact ⟨k,p,t,x,d,b,j⟩
  · rintro ⟨k,p,t,x,m,h,z⟩
    exact ⟨(1+k,p),(indexed_iff ..).mpr ⟨k,x,rfl⟩,(associated ..).mpr ⟨t,m,h,z⟩⟩

end Dogma.Guarantee.Review.Principal
