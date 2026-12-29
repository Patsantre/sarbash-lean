import Dogma.OffsetLocal
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 18000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local
open Cession LocalKey

def ref (x : Docket) : Index :=
  let p := x.f.price.event.move
  ⟨p.key,p.deal,x.f.counter.b.key,x.f.counter.b.deal⟩

def translate (x : Docket) : Docket :=
  let i := ref x
  {x with
   f:={x.f with counter:={x.f.counter with b:=LocalKey.rename i x.f.counter.b}}
   bars:={x.bars with counter:=LocalKey.rename i x.bars.counter}
   controls:={x.controls with vetoes:=x.controls.vetoes.map (adjust i)}}

def link (i : Index) (a : Accepted) := {a with opposite:=LocalKey.rename i a.opposite}

theorem sameDocument (x : Docket) (a : Accepted) :
    normalize (link (ref x) a)=named (translate x).f ↔ normalize a=named x.f := by
  have h : ∀ a b,link (ref x) a=link (ref x) b ↔ a=b := by
    intro u v
    have inv (j) : link (ref x) (link (ref x) j)=j := by simp [link,again]
    exact ⟨fun e => by simpa only [inv] using congrArg (link (ref x)) e,congrArg (link (ref x))⟩
  exact h (normalize a) (named x.f)

theorem documents (x : Docket) (xs : List Accepted) :
    (∃ a∈xs.map (link (ref x)),normalize a=named (translate x).f) ↔
      ∃ a∈xs,normalize a=named x.f := by
  constructor
  · rintro ⟨a,m,h⟩
    obtain ⟨j,u,rfl⟩ := List.mem_map.mp m
    exact ⟨j,u,(sameDocument ..).mp h⟩
  · rintro ⟨a,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,(sameDocument ..).mpr h⟩

theorem sameBars (x) : (translate x).bars.counter=(translate x).f.counter.b ↔
    x.bars.counter=x.f.counter.b := LocalKey.unique _ _ _

theorem sameTitle (x) : title (translate x)=title x := by
  rfl

theorem stillLimited (x) (n : Item Statement) (a : n.what.active=(ref x).right) (b : n.what.passive=(ref x).left) :
    Verified.Within (translate x).controls (sign (ref x) n) ↔ Verified.Within x.controls n := by
  rw [←Verified.within_iff,←Verified.within_iff]
  simp [Verified.within,translate,List.all_eq_true,List.mem_map]
  constructor
  · intro h t m
    have u := h t m
    rwa [protect _ _ _ a b] at u
  · intro h j m
    rw [protect _ _ _ a b]
    exact h j m

def AcceptedAct (x : Docket) (q : Document) (s : Share) (z : Bal) :=
  Identifies (ref x) q ∧ Permitted (translate x) (sign (ref x) q.n) s z

def answer (x : Docket) (q : Document) : Except Fault Actual :=
  (identify (ref x) q).map (act (translate x))

theorem allowed (x q s z) : answer x q=.ok (.ok (.ok (.posted s z))) ↔
    AcceptedAct x q s z := by
  unfold answer AcceptedAct
  cases h : identify (ref x) q with
  | error e =>
    have bad : ¬Identifies (ref x) q := fun g => by
      have b := (LocalKey.identified _ _ _).mpr ⟨g,rfl⟩
      rw [h] at b;contradiction
    simp [Except.map,bad]
  | ok n =>
    obtain ⟨v,rfl⟩ := (LocalKey.identified ..).mp h
    simp [Except.map,v,authorized]


def opportunity (x : Docket) : Except Fault Finding :=
  if LocalKey.different (ref x) then .ok (possible (translate x)) else .error .duplicate

def restore (x : Docket) (n : Item Statement) : Document :=
  ⟨sign (ref x) n,some (ref x).rightDeal⟩

theorem witness (x n s z) (g : LocalKey.different (ref x)=true)
    (p : Permitted (translate x) n s z) : AcceptedAct x (restore x n) s z := by
  rcases p with ⟨f,u,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,w,p11,p12,p13⟩
  have a : key (ref x) n.what.active=(ref x).right := by
    have y : n.what.active=key (ref x) (ref x).right := w.2.2.2.2.2.2.1
    rw [y,twice]
  refine ⟨⟨(LocalKey.distinct ..).mp g,w.2.2.2.2.2.2.2.2.1,w.2.2.2.2.2.2.2.1,a,rfl⟩,?_⟩
  simp only [restore,LocalKey.exact]
  exact ⟨f,u,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,w,p11,p12,p13⟩

theorem possible_iff (x) : opportunity x=.ok (.ok (.ok .yes)) ↔
    ∃ q s z,AcceptedAct x q s z := by
  unfold opportunity
  split
  · next g =>
    rw [Except.ok.injEq,possibility]
    exact ⟨fun ⟨n,s,z,p⟩ => ⟨_,s,z,witness x n s z g p⟩,
      fun ⟨q,s,z,_,p⟩ => ⟨_,s,z,p⟩⟩
  · next h =>
    constructor
    · intro y;cases y
    · rintro ⟨q,s,z,v,_⟩
      exact False.elim (h ((LocalKey.distinct ..).mpr v.1))

theorem limitsRespected (x q s z) (p : answer x q=.ok (.ok (.ok (.posted s z)))) :
    Verified.Within x.controls q.n ∧ title x=.ok s ∧ opportunity x=.ok (.ok (.ok .yes)) := by
  have a := (allowed ..).mp p
  have t := Papers.sameTitle _ _ _ _ ((authorized ..).mpr a.2)
  have m := (possible_iff ..).mpr ⟨q,s,z,a⟩
  refine ⟨(stillLimited x q.n a.1.2.2.2.1 a.1.2.2.1).mp ?_,(sameTitle x).symm.trans t.1,m⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := a.2
  exact h

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local
