import Dogma.NoticeLedger
set_option autoImplicit false
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger



def Sufficient (f : File) (q : Question) :=
  (f.raw.scope q.plan.notice.trigger).exhaustive=.yes ∧
  (q.plan.notice.test≠.literal → f.incoming.scope.exhaustive=.yes) ∧
  (full f.raw=true ∨ (f.raw.scope q.plan.notice.trigger).expired=.yes)

def sufficient (f : File) (q : Question) :=
  let s := f.raw.scope q.plan.notice.trigger
  s.exhaustive == .yes &&
    (q.plan.notice.test == .literal || f.incoming.scope.exhaustive == .yes) &&
    (full f.raw || s.expired == .yes)

theorem sufficient_iff (f q) : sufficient f q=true ↔ Sufficient f q := by
  by_cases h : q.plan.notice.test=.literal <;> simp [sufficient,Sufficient,h,and_assoc]

theorem byDelivery {f : File} (p : f.incoming.scope.exhaustive=.yes)
    (m : f.outgoing.scope.exhaustive≠.yes) (q : Question) :
    Sufficient f q ↔ q.plan.notice.trigger=.delivery ∧ f.incoming.scope.expired=.yes := by
  cases t : q.plan.notice.trigger <;>
    simp [Sufficient,full,File.raw,File.packet,Packet.scope,t,p,m]

theorem byDispatch {f : File} (p : f.outgoing.scope.exhaustive=.yes)
    (m : f.incoming.scope.exhaustive≠.yes) (q : Question) :
    Sufficient f q ↔ q.plan.notice.trigger=.dispatch ∧ q.plan.notice.test=.literal ∧
      f.outgoing.scope.expired=.yes := by
  cases t : q.plan.notice.trigger <;>
    simp [Sufficient,full,File.raw,File.packet,Packet.scope,t,p,m]

theorem preserves {f : File} {q : Question} (h : Channel.Enough f.raw q) :
    Sufficient f q := by
  obtain ⟨a,b⟩ := Channel.requiredScope _ _ h
  exact ⟨a,b,h.elim Or.inl (fun x => Or.inr x.1)⟩

theorem strictExtension {f : File} (q : Question)
    (s : f.outgoing.scope.exhaustive=.no) (d : f.incoming.scope.exhaustive=.yes)
    (e : f.incoming.scope.expired=.yes) (r : q.plan.notice.trigger=.delivery) :
    Channel.enough f.raw q=false ∧ sufficient f q=true := by
  exact ⟨by simp [Channel.enough,full,r,File.raw,File.packet,s],
    (sufficient_iff ..).mpr ((byDelivery d (by simp [s]) q).mpr ⟨r,e⟩)⟩




inductive Selected : List Letter → List Letter → Prop
  | nil : Selected [] []
  | skip {x xs ys} : Selected xs ys → Selected (x::xs) ys
  | take {x xs ys} : Selected xs ys → Selected (x::xs) (x::ys)

def subsets : List Letter → List (List Letter)
  | [] => [[]]
  | x::xs => (subsets xs).bind fun ys => [ys,x::ys]

theorem selected_iff (xs ys) : ys ∈ subsets xs ↔ Selected xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp [subsets]
    exact ⟨fun h => h.symm ▸ Selected.nil,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    simp [subsets,Joint.collect,ih]
    constructor
    · rintro ⟨zs,h,rfl|rfl⟩
      · exact .skip h
      · exact .take h
    · intro h
      cases h with
      | skip m => exact ⟨_,m,.inl rfl⟩
      | take m => exact ⟨_,m,.inr rfl⟩

def merge (xs ys : List Letter) :=
  xs.filter (fun x => decide (x.key ∉ ys.map Letter.key)) ++ ys



def Extends (c : Copy) (before after : List Letter) :=
  (∀ x ∈ before, x ∈ after) ∧ (c.denies=true → after=[]) ∧
  (c.scope.exhaustive=.yes → ∀ x ∈ after, x ∈ before)

def fits (c : Copy) (before after : List Letter) :=
  subset before after && (!c.denies || after.isEmpty) &&
    (c.scope.exhaustive != .yes || subset after before)

theorem fits_iff (c before after) : fits c before after=true ↔ Extends c before after := by
  have a : (!c.denies || after.isEmpty)=true ↔ (c.denies=true → after=[]) := by
    cases c.denies <;> cases after <;> simp [List.isEmpty]
  by_cases e : c.scope.exhaustive=.yes <;>
    simp only [fits,Extends,Bool.and_eq_true,a,Bool.or_eq_true,subset_iff,bne_iff_ne,
      and_assoc] <;> simp [e]

def Compatible (f : File) (xs : List Letter) :=
  Dated f.cut xs ∧ ∀ v, Extends (f.copy v) (entries v f.observed) (entries v xs)

def compatible (f : File) (xs : List Letter) :=
  dated f.cut xs && fits f.outgoing (entries .dispatch f.observed) (entries .dispatch xs) &&
    fits f.incoming (entries .delivery f.observed) (entries .delivery xs)

theorem compatible_iff (f xs) : compatible f xs=true ↔ Compatible f xs := by
  simp only [compatible,Compatible,Bool.and_eq_true,dated_iff,fits_iff,and_assoc]
  exact and_congr_right' ⟨fun ⟨a,b⟩ v => by cases v; exact a; exact b,
    fun h => ⟨h .dispatch,h .delivery⟩⟩

def Completion (f : File) (extra xs : List Letter) :=
  (∃ ys, Selected extra ys ∧ merge f.observed ys=xs) ∧ Compatible f xs

def candidates (f : File) (extra : List Letter) :=
  ((subsets extra).map (merge f.observed)).filter (compatible f)

theorem candidates_iff (f extra xs) : xs ∈ candidates f extra ↔ Completion f extra xs := by
  simp only [candidates,List.mem_filter,List.mem_map,selected_iff,compatible_iff,Completion]

theorem merge_nil (xs : List Letter) : merge xs []=xs := by
  unfold merge
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filter] at *
    exact ih

theorem initial {f : File} (h : Valid f) (extra) : Completion f extra f.observed := by
  have select : Selected extra [] := by
    induction extra with
    | nil => exact .nil
    | cons _ _ ih => exact .skip ih
  exact ⟨⟨[],select,merge_nil _⟩,h.1,fun v =>
    ⟨fun _ p => p,(h.2 v).2.2.2.2.1,fun _ _ p => p⟩⟩

theorem noExtras {f : File} {xs} (h : Completion f [] xs) : xs=f.observed := by
  obtain ⟨⟨ys,m,rfl⟩,_⟩ := h
  cases m
  exact merge_nil _



theorem exactRows {f : File} {xs} (h : Valid f) (w : Compatible f xs) (v)
    (seal : (f.copy v).scope.exhaustive=.yes) (x) :
    x ∈ entries v xs ↔ x ∈ (f.copy v).rows := by
  rw [← (closed (h.2 v) seal).2 x]
  exact ⟨(w.2 v).2.2 seal x,(w.2 v).1 x⟩

theorem negative {f : File} {xs} (w : Compatible f xs) (v)
    (no : (facts f v).occurred=.no) : entries v xs=[] := by
  obtain ⟨empty,denied|seal⟩ := (occurrence_iff ..).2.1.mp no
  · exact (w.2 v).2.1 denied
  · cases e : entries v xs with
    | nil => rfl
    | cons a as =>
      have known := (w.2 v).2.2 seal a (by simp [e])
      rw [empty] at known
      contradiction

theorem noPost {f : File} {xs} (w : Compatible f xs)
    (no : (facts f .dispatch).occurred=.no) : xs=[] := by
  have e := negative w .dispatch no
  cases xs with
  | nil => rfl
  | cons => contradiction




theorem extension_iff (f xs) : (∃ extra, Completion f extra xs) ↔ Compatible f xs := by
  constructor
  · rintro ⟨_,_,w⟩; exact w
  intro w
  have self : Selected xs xs := by
    clear w
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .take ih
  have keys : ∀ x ∈ f.observed, x.key ∈ xs.map Letter.key := by
    intro x p
    have m := (w.2 .dispatch).1 (post x) (List.mem_map_of_mem post p)
    obtain ⟨y,j,e⟩ := List.mem_map.mp m
    have same := congrArg Letter.key e
    exact List.mem_map.mpr ⟨y,j,same⟩
  refine ⟨xs,⟨xs,self,?_⟩,w⟩
  have erase (ls : List Letter) (h : ∀ x ∈ ls, x.key ∈ xs.map Letter.key) :
      ls.filter (fun x => decide (x.key ∉ xs.map Letter.key))=[] := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      simp only [List.filter,h x (.head _),ih (fun y g => h y (.tail _ g))]
      rfl
  unfold merge
  rw [erase f.observed keys]; rfl

end Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger
