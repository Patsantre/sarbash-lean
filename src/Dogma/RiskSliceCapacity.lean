import Dogma.AssignmentLocalResult
import Dogma.OffsetContext
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Dogma.RiskSlice
open Cession Offset Offset.Triangle Offset.Triangle.ByAssignment
open Offset.Triangle.ByAssignment.Current Offset.Triangle.ByAssignment.Current.Papers
open Offset.LocalKey



def appliesTo (f : File) (v : Veto.Terms) :=
  (v.byParty = none ∨ v.byParty = some f.price.event.move.debtor) ∧
  (v.onClaim = none ∨ v.onClaim = some f.counter.b.key ∨ v.onClaim = some f.price.event.move.key)

instance (f : File) (v : Veto.Terms) : Decidable (appliesTo f v) := by
  unfold appliesTo
  infer_instance

def trim (f : File) (bound : Nat) : List Veto.Terms → Nat
  | [] => bound
  | v::vs => if appliesTo f v then min v.above (trim f bound vs) else trim f bound vs

theorem trim_iff (f bound vs n) :
    n ≤ trim f bound vs ↔ n ≤ bound ∧ ∀ v ∈ vs, appliesTo f v → n ≤ v.above := by
  induction vs with
  | nil => simp [trim]
  | cons v vs ih =>
    by_cases h : appliesTo f v <;> simp [trim,h,ih,Nat.le_min, and_left_comm]

def bound (x : Docket) (s : Share) :=
  trim x.f (min s.acquired.b.units x.f.counter.b.units) x.controls.vetoes

theorem bound_iff (x s n) :
    n ≤ bound x s ↔ n ≤ s.acquired.b.units ∧ n ≤ x.f.counter.b.units ∧
      Verified.Within x.controls (proposed x.f x.instant 0 n) := by
  simp only [bound,trim_iff,Nat.le_min,Verified.Within,proposed,appliesTo,and_assoc,and_imp]



def capacity (x : Docket) (s : Share) : Nat :=
  match Local.opportunity x with
  | .ok (.ok (.ok .yes)) => bound x s
  | _ => 0

def Can (x : Docket) (n : Nat) :=
  n = 0 ∨ ∃ q s z, Local.AcceptedAct x q s z ∧ z.net = n

theorem fits {x : Docket} {q s z} (a : Local.AcceptedAct x q s z) :
    z.net ≤ bound x s := by
  have hit := (Local.allowed ..).mpr a
  obtain ⟨_,h,k,_,_,u,_⟩ := Local.balances _ _ _ _ hit
  obtain ⟨w,_,_⟩ := Local.limitsRespected _ _ _ _ hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,links,_⟩ := a.2
  have fromParty : q.n.what.fromParty = x.f.price.event.move.debtor := links.2.2.1
  have active : q.n.what.active = x.f.counter.b.key := a.1.2.2.2.1
  have passive : q.n.what.passive = x.f.price.event.move.key := a.1.2.2.1
  rw [bound_iff]
  refine ⟨by omega,by omega,?_⟩
  simp only [Verified.Within,fromParty,active,passive,proposed] at w ⊢
  exact fun v m g l => Nat.le_trans u (w v m g l)

theorem freshAbove (f : File) (t : Moment) (i n : Nat) (hi : Verified.unused f ≤ i) :
    Verified.fresh f (proposed f t i n) = true := by
  rw [Verified.fresh_iff]
  simp only [Verified.unused] at hi
  have aux (a b c : Nat) (h : a+b+c+1 ≤ i) : i ≠ a ∧ i ≠ b ∧ i ≠ c := by omega
  have v := aux _ _ _ hi
  refine ⟨v.1,?_,?_⟩
  · intro h
    simp only [h,Option.getD] at v
    exact v.2.2 rfl
  · intro w h
    simp only [h,Option.map,Option.getD] at v
    exact v.2.1




theorem resized {x : Docket} {d s z} (hit : Local.AcceptedAct x d s z)
    (i n : Nat) (hi : Verified.unused x.f ≤ i) (hn : 0 < n) (le : n ≤ bound x s) :
    ∃ q y, Local.AcceptedAct x q s y ∧ q.n.uid = i ∧ q.n.what.amount = n ∧ y.net = n := by
  let a := Local.translate x
  let w := sign (Local.ref x) d.n
  have old : act a w = .ok (.ok (.posted s z)) := (authorized ..).mpr hit.2
  obtain ⟨f,u,rd,_⟩ := (Papers.posted ..).mp old
  have h := (prepared ..).mpr rd
  obtain ⟨passage,report⟩ := (standard _ _ _ _ _ _ h).mp old
  obtain ⟨sep,_,_,_,bk⟩ := (Verified.posted_iff ..).mp report
  obtain ⟨y,newBook⟩ := reissue bk i n hn
  have facts := ((book_iff ..).mp newBook).2.2.1
  have times := (Verified.timely_iff a.controls f (proposed f a.instant i n)).mpr
    (fun _ => ⟨(born facts).1,Verified.mature facts⟩)
  have fe := (sameFile _ _ _ rd).1
  obtain ⟨la,lc,vl⟩ := (bound_iff ..).mp le
  have limited : Verified.Within a.controls (proposed f a.instant i n) := by
    rw [fe]
    exact (Local.stillLimited x (proposed x.f x.instant 0 n) rfl rfl).mpr vl
  have spare := freshAbove f a.instant i n (by rw [fe];exact hi)
  have newAct := (standard a (proposed f a.instant i n) f u s y h).mpr
    ⟨passage,(Verified.posted_iff ..).mpr ⟨sep,spare,times,limited,newBook⟩⟩
  have eq := Local.witness x _ _ _ ((LocalKey.distinct ..).mpr hit.1.1)
    ((authorized ..).mp newAct)
  refine ⟨_,y,eq,rfl,rfl,?_⟩
  obtain ⟨_,c,l,_,_,k,p,_⟩ := Local.balances _ _ _ _ ((Local.allowed ..).mpr eq)
  change y.net ≤ n at k
  change y.net = n ∨ _ at p
  omega

theorem room {x : Docket} {s n} (t : title x = .ok s) (i : Nat)
    (fresh : Verified.unused x.f ≤ i) (pos : 0 < n) (h : n ≤ capacity x s) :
    ∃ q y, Local.AcceptedAct x q s y ∧ q.n.uid = i ∧ q.n.what.amount = n ∧ y.net = n := by
  unfold capacity at h
  split at h
  · next v =>
    obtain ⟨d,b,z,g⟩ := (Local.possible_iff ..).mp v
    have title' := (Local.limitsRespected _ _ _ _ ((Local.allowed ..).mpr g)).2.1
    cases Except.ok.inj (title'.symm.trans t)
    exact resized g i n fresh pos h
  · omega

theorem capacity_iff {x : Docket} {s} (t : title x = .ok s) (n : Nat) :
    n ≤ capacity x s ↔ Can x n := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact .inl hn
    obtain ⟨d,y,a,_,_,k⟩ := room t (Verified.unused x.f) (Nat.le_refl _) (by omega) h
    exact .inr ⟨d,s,y,a,k⟩
  · rintro (rfl | ⟨d,b,z,g,rfl⟩)
    · exact Nat.zero_le _
    obtain ⟨_,tb,o⟩ := Local.limitsRespected _ _ _ _ ((Local.allowed ..).mpr g)
    cases Except.ok.inj (tb.symm.trans t)
    simpa only [capacity,o] using fits g

theorem positive_iff {x : Docket} {s} (t : title x = .ok s) :
    0 < capacity x s ↔ Local.opportunity x = .ok (.ok (.ok .yes)) := by
  constructor
  · unfold capacity
    split <;> simp_all
  · intro h
    obtain ⟨d,b,z,g⟩ := (Local.possible_iff ..).mp h
    have pos := (Local.balances _ _ _ _ ((Local.allowed ..).mpr g)).2.2.2.2.1
    exact Nat.lt_of_lt_of_le pos ((capacity_iff t _).mpr (.inr ⟨d,b,z,g,rfl⟩))

theorem timingAndDocuments {x : Docket} {s} (t : title x = .ok s)
    (h : 0 < capacity x s) :
    (∃ a, x.f.price.event.cause = .agreement a) ∧
    x.bars.original = x.f.price.initial.b ∧ x.bars.counter = x.f.counter.b ∧
    x.bars.complete = .yes ∧
    ∃ u, Cut.At x.f.mail x.f.price.event.move x.instant u ∧
      (∀ e, Cut.At x.f.mail x.f.price.event.move x.instant e → u.through e = true) ∧
      AtNotice (Local.translate x) u ∧ Window.Clear x.bars.xs x.instant ∧
      (x.view = .realBefore → x.recall = .alsoAtNotice → Window.Clear x.bars.xs u) := by
  obtain ⟨d,b,z,g⟩ := (Local.possible_iff ..).mp ((positive_iff t).mp h)
  obtain ⟨_,_,_,a,c,k,_⟩ := Local.paperwork _ _ _ _ ((Local.allowed ..).mpr g)
  obtain ⟨_,u,f,v,r,l,_⟩ := g.2
  obtain ⟨_,_,i,j⟩ := (Cut.date ..).mp f.2
  exact ⟨((title_iff ..).mp t).2.2.2.2.1.resolve_right (by intro bad; cases bad),
    a,c,k,u,i,j,v,r,l⟩
end Dogma.RiskSlice
