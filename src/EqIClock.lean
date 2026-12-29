import EqAClaims
import EqB
import EqCOld
set_option autoImplicit false
namespace Compare.I
open Life Life.Model Obligations.DebtAssumption
open Obligations.Surety (Moment)



def shift (e : Event) := {e with order := e.order + 1}
def liftMoment (m : Moment) : Moment := ⟨m.day,m.withinDay+1⟩
def dated (v : B.Totals) : B.Totals :=
  {v with dated := v.dated.map (fun p => (liftMoment p.1,p.2))}

theorem clocks (x y : Event) :
    B.stamp (shift x) = A.atEvent x ∧ C.stamp x = A.atEvent x ∧
    C.pre y = A.justBefore y ∧
    before (shift x) (shift y) = before x y ∧
    ((C.pre y).before (B.stamp (shift x)) = false ↔ before x y = true) :=
  ⟨rfl,rfl,rfl,(B.stamp_before _ _).symm.trans (A.event_order x y), A.strict_cut x y⟩

theorem sameEnd (i : Input) : (C.today i).cut = A.close i.raw := by
  have eq (xs : List Event) : C.width xs = A.maxSlot xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [C.width,A.maxSlot,ih]
  exact congrArg (Moment.mk i.raw.asOf) (eq (visible i.raw))

theorem shiftValid {t : Terms} {xs : List Event} (v : Timeline.Valid t xs) :
    Timeline.Valid t (xs.map shift) := by
  have empty (l : List Event) : l.map shift = [] ↔ l = [] := by cases l <;> simp
  refine ⟨v.distinct,by simpa only [Ne,empty] using v.nonempty,?_⟩
  have cut (as bs : List Event) (e : Event) (ys : List Event)
      (s : ys.map shift = as ++ e :: bs) :
      ∃ u x w, ys = u ++ x :: w ∧ as = u.map shift ∧ e = shift x := by
    induction as generalizing ys with
    | nil =>
      cases ys with
      | nil => contradiction
      | cons x w => exact ⟨[],x,w,rfl,rfl,(List.cons.inj s).1.symm⟩
    | cons a as ih =>
      cases ys with
      | nil => contradiction
      | cons x ys =>
        obtain ⟨rfl',s'⟩ := List.cons.inj s
        obtain ⟨u,y,w,e1,e2,e3⟩ := ih ys s'
        exact ⟨x::u,y,w,by rw [e1];rfl,by rw [← rfl',e2];rfl,e3⟩
  intro as e bs seq
  obtain ⟨u,x,w,seq',rfl,rfl⟩ := cut _ _ _ _ seq
  have g := v.atRow _ _ _ seq'
  refine ⟨g.own,?_,by rw [empty];exact g.start,?_,g.named,?_,?_,?_⟩
  · intro y m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact g.fresh z mz
  · intro y m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact (clocks z x).2.2.2.1.trans (g.ordered z mz)
  · intro r hr
    obtain ⟨ne,y,hy,id,kind⟩ := g.targets r hr
    exact ⟨ne,shift y,List.mem_map_of_mem _ hy,id,kind⟩
  · have s := g.supported
    unfold Timeline.Supported at s ⊢
    simp only [shift]
    cases f : x.fact <;> rw [f] at s <;> simp only at s ⊢ <;> try exact s
    · intro hp
      obtain ⟨y,m,q⟩ := s hp
      exact ⟨shift y,List.mem_map_of_mem _ m,q⟩
    · obtain ⟨y,m,q⟩ := s
      exact ⟨shift y,List.mem_map_of_mem _ m,q⟩
  · intro y m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact g.single z mz

theorem shiftFold (t : Terms) (xs : List Event) (v : B.Totals) :
    (xs.map shift).foldl (B.advance t) (dated v) = dated (xs.foldl (B.advance t) v) := by
  have step (b : B.Totals) (e : Event) :
      B.advance t (dated b) (shift e) = dated (B.advance t b e) := by
    have same : B.effect t (shift e) = B.effect t e := rfl
    unfold B.advance
    rw [same]
    cases B.effect t e <;> try rfl
    simp only [dated,B.push]
    split <;> split <;> rfl
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.foldl_cons,step,ih]

def policyId (h : History) : Nat :=
  ((C.readFrame (Timeline.project h)).policy.map Event.id).getD 0

def basis (i : Input) : B.Basis :=
  let t := i.raw.terms
  let q := A.close i.raw
  let d := A.encodeOld i.raw q
  let o := ((visible i.raw).head?.map A.atEvent).getD ⟨0,0⟩
  ⟨0,policyId i.raw,o,q,t.debt,d.a.ref.agreement,d.a.ref.version,d.a.signers,
   d.a.business,d.a.clause,d.a.notBefore,d.f,C.schedule i.rules.breachD⟩

def oldFile (i : Input) := B.dossier i.raw.terms (basis i) ((visible i.raw).map shift)
def oldPrefix (i : Input) (xs : List Event) :=
  B.oldRun i.raw.terms (basis i) (B.start i.raw.terms) (xs.map shift)
def oldStream (i : Input) := oldPrefix i (visible i.raw)

theorem document (i : Input) :
    B.agreement i.raw.terms (basis i) = (A.encodeOld i.raw (A.close i.raw)).a ∧
    (basis i).evidence = (A.encodeOld i.raw (A.close i.raw)).f ∧
    (basis i).evidence.completeThrough = A.close i.raw := by
  refine ⟨?_,rfl,(A.ref_fields _ _ _).2.2.2.2.2⟩
  unfold B.agreement B.reference basis A.encodeOld A.encode
  split
  · rfl
  split <;> rfl

theorem decision (i : Input) (q : Moment) :
    B.ruling i.raw.terms (basis i) q = (A.encodeOld i.raw (A.close i.raw)).run q := by
  rw [B.ruling,(document i).1,A.Dossier.run,← (document i).2.1,(document i).2.2]
  rfl

theorem rowFields (i : Input) (e : Event) {p w n : Nat}
    (h : e.fact = .paid p i.raw.terms.creditor w n) :
    B.entry i.raw.terms (basis i) (shift e) =
    some ⟨e.debt,e.id,A.atEvent e,.external ⟨p,i.raw.terms.creditor,0,n,
      if p = i.raw.terms.surety then .priorSurety (policyId i.raw) w else .principal⟩⟩ :=
  B.entry_fields _ _ _ h

theorem prefixValue {i : Input} {xs : List Event}
    (ok : ∀ e ∈ xs, B.Proper i.raw.terms (basis i) (shift e)) :
    ∃ s, oldPrefix i xs = .ok s ∧ B.readOld s = dated (B.totals i.raw.terms xs) := by
  obtain ⟨s,h,r⟩ := B.old_total (c := basis i) (t := i.raw.terms) (xs := xs.map shift) (by
    intro e m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact ok _ mx)
  exact ⟨s,h,r.trans (shiftFold _ _ {left := i.raw.terms.principal})⟩
end Compare.I
