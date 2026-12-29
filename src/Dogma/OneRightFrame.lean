import Dogma.RetainedRightMoves



set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight.Common
open AssetReturn (options options_iff)

def current (f : File) : File :=
  {f with rows:=f.rows.filter fun e => e.act.time.through f.cut}

theorem present (f e) : e ∈ (current f).rows ↔ e ∈ f.rows ∧ e.act.time.through f.cut=true := by
  simp [current,List.mem_filter]

theorem samePast (f : File) (xs : List Entry)
    (h : ∀ e ∈ xs, e.act.time.through f.cut=false) :
    current {f with rows:=f.rows++xs}=current f := by
  have k : xs.filter (fun e => e.act.time.through f.cut) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a i
    obtain ⟨j,u⟩ := List.mem_filter.mp i
    rw [h a j] at u
    contradiction
  have append (ys : List Entry) (k : Entry → Bool) :
      (ys++xs).filter k=ys.filter k++xs.filter k := by
    induction ys with
    | nil => rfl
    | cons e es ih => cases z : k e <;> simp [List.filter,z,ih]
  simp [current,append,k]

def joins (f : File) (same x y : Bool) :=
  !same || (f.first.link.main.object==f.second.link.main.object && x==y)

def compatible (e : Evidence) (f : File) (a b : Report) :=
  e.options.any fun same => (options f.first.property).any fun x =>
    (options f.second.property).any fun y => joins f same x y &&
    (options f.first.related).any (fun r => (x && r)==a.applies) &&
    (options f.second.related).any (fun r => (y && r)==b.applies)

def Can (q : Option Bool) (v : Bool) := q=none ∨ q=some v

def CommonFacts (e : Evidence) (f : File) (a b : Report) :=
  ∃ same x y, e.allows same=true ∧ Can f.first.property x ∧ Can f.second.property y ∧
    (same=true → f.first.link.main.object=f.second.link.main.object ∧ x=y) ∧
    (∃ r, Can f.first.related r ∧ (x && r)=a.applies) ∧
    ∃ s, Can f.second.related s ∧ (y && s)=b.applies

theorem joins_iff (f s x y) : joins f s x y=true ↔
    (s=true → f.first.link.main.object=f.second.link.main.object ∧ x=y) := by
  cases s <;> simp [joins]

theorem compatible_iff (e f a b) : compatible e f a b=true ↔ CommonFacts e f a b := by
  simp only [compatible,CommonFacts,Can,List.any_eq_true,Evidence.option_iff,
    options_iff,Bool.and_eq_true,joins_iff,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨s,h,x,p,y,q,u⟩
    exact ⟨s,x,y,h,p,q,u⟩
  rintro ⟨s,x,y,h,p,q,u⟩
  exact ⟨s,h,x,p,y,q,u⟩

def together (v : Reading) (e : Evidence) (f : File) :=
  (evaluate v (current f)).filter (fun r => compatible e f r.1 r.2)

def Whole (v : Reading) (e : Evidence) (f : File) (a b : Report) :=
  Frame (current f) ∧ Law v (request (current f) f.first) a ∧
  Law v (request (current f) f.second) b ∧ CommonFacts e f a b

theorem pair_iff (v e f a b) : (a,b) ∈ together v e f ↔ Whole v e f a b := by
  simp only [together,List.mem_filter,evaluate_iff,compatible_iff,and_assoc]
  rfl

theorem equal (v f a b) (m : (a,b) ∈ together v .yes f)
    (i : f.first.related=some true) (j : f.second.related=some true) :
    a.applies=b.applies := by
  obtain ⟨s,x,y,u,_,_,link,⟨r,p,q⟩,t,k,l⟩ := ((pair_iff ..).mp m).2.2.2
  have s1 : s=true := u
  obtain ⟨_,d⟩ := link s1
  simp [Can,i] at p
  simp [Can,j] at k
  rw [← q,← l,p,k,d]

theorem preserve (v f a b)
    (id : Evidence) (u : id.allows false=true) :
    (a,b) ∈ together v id f ↔ (a,b) ∈ evaluate v (current f) := by
  constructor
  · exact fun h => (List.mem_filter.mp h).1
  · intro m
    obtain ⟨_,i,j⟩ := (evaluate_iff ..).mp m
    obtain ⟨x,r,k,l,t⟩ := i.2.2.2.1
    obtain ⟨y,s,p,q,w⟩ := j.2.2.2.1
    exact List.mem_filter.mpr ⟨m,(compatible_iff ..).mpr
      ⟨false,x,y,u,k,p,fun e => False.elim (by contradiction),⟨r,l,t⟩,s,q,w⟩⟩
end Dogma.Backing.Return.RetainedRight.Common
