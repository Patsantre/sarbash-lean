import Dogma.GuaranteeClosingNotice




set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation

abbrev Index := Moment × Ground
abbrev World := Index → Bool
def idx (e : Observation) : Index := (e.atTime,e.reason)
def relevant (r : Reading) (d : Docket) (e : Observation) :=
  known r d {e with learned:=.yes}

def pool (r : Reading) (d : Docket) :=
  let evidence := d.records ++ (d.letters.filter Post.aboutEnd).map expressed
  evidence.filter (relevant r d)

theorem belongs (r d e) :
    e ∈ pool r d ↔
      (e ∈ d.records ∨ ∃ m ∈ d.letters, m.aboutEnd=true ∧ expressed m=e) ∧
      e.guarantee=(text d.file.source).id ∧ e.byWhom=(text d.file.source).parties.guarantor ∧
      e.atTime.inside (atIssue d.file.source) d.file.source.cut=true ∧
      onFile r d.file e.atTime e.reason=true := by
  simp [pool,List.mem_filter,Joint.append,List.mem_map,relevant,known,and_assoc]

def Possible (xs : List Observation) (w : World) :=
  ∀ e ∈ xs, e.learned.allows (w (idx e))=true

def permitted (xs : List Observation) (w : World) :=
  xs.all fun e => e.learned.allows (w (idx e))

theorem permitted_iff (xs w) : permitted xs w=true ↔ Possible xs w := List.all_eq_true



def base (xs : List Observation) (i : Index) :=
  xs.any fun e => e.learned==.yes && idx e==i

def pick (xs : List Observation) (i : Option Index) : World :=
  fun j => base xs j || i==some j

def pivots (xs : List Observation) : List (Option Index) :=
  none :: xs.map (fun e => some (idx e))

def Point (xs : List Observation) (w : World) (t : Moment) :=
  ∃ e ∈ xs, w (idx e)=true ∧ e.atTime=t

def first (xs : List Observation) (w : World) :=
  Offset.Cut.earliest ((xs.filter (fun e => w (idx e))).map Observation.atTime)

theorem forced (xs j) :
    base xs j=true ↔ ∃ e ∈ xs, e.learned=.yes ∧ idx e=j := by
  simp [base,List.any_eq_true]

theorem below {xs w} (h : Possible xs w) (i : Option Index)
    (agree : ∀ j, i=some j → w j=true) (j : Index) (a : pick xs i j=true) :
    w j=true := by
  simp only [pick,Bool.or_eq_true,beq_iff_eq,forced] at a
  rcases a with ⟨e,g,y,rfl⟩|eq
  · have m := h e g
    simpa [y,Evidence.allows] using m
  · exact agree j eq

theorem smaller {xs w} (h : Possible xs w) (i : Option Index)
    (agree : ∀ j, i=some j → w j=true) :
    Possible xs (pick xs i) := by
  intro e m
  have a := h e m
  cases k : e.learned with
  | unknown => rfl
  | yes =>
    have b := (forced ..).mpr (show ∃ u ∈ xs, u.learned=.yes ∧ idx u=idx e from ⟨e,m,k,rfl⟩)
    simp [Evidence.allows,pick,b]
  | no =>
    have f : pick xs i (idx e)=false := by
      apply Bool.eq_false_iff.mpr
      intro p
      have b := below h i agree (idx e) p
      simp [k,b,Evidence.allows] at a
    simp [Evidence.allows,f]
  | conflict => simp [k,Evidence.allows] at a

theorem first_iff (xs w t) : first xs w=some t ↔
    Point xs w t ∧ ∀ u, Point xs w u → t.through u=true := by
  have mem (v : Moment) :
      v ∈ (xs.filter (fun e => w (idx e))).map Observation.atTime ↔ Point xs w v := by
    simp [Point,List.mem_map,List.mem_filter,and_assoc]
  simp only [first,Offset.Cut.first,mem]

theorem absent (xs w) : first xs w=none ↔ ∀ t, ¬ Point xs w t := by
  rw [first,Offset.Cut.empty]
  constructor
  · intro a t h
    obtain ⟨e,m,n,rfl⟩ := h
    have k : e.atTime ∈ (xs.filter (fun p => w (idx p))).map Observation.atTime :=
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨m,n⟩,rfl⟩
    rw [a] at k
    contradiction
  · intro a
    cases b : (xs.filter (fun p => w (idx p))).map Observation.atTime with
    | nil => rfl
    | cons t ts =>
      have j : t ∈ (xs.filter (fun p => w (idx p))).map Observation.atTime := by
        rw [b]; exact .head _
      obtain ⟨e,k,rfl⟩ := List.mem_map.mp j
      exact (a _ ⟨e,(List.mem_filter.mp k).1,(List.mem_filter.mp k).2,rfl⟩).elim




theorem representative {xs w} (h : Possible xs w) :
    ∃ i ∈ pivots xs, Possible xs (pick xs i) ∧ first xs (pick xs i)=first xs w := by
  cases a : first xs w with
  | none =>
    have k : ∀ j, (none : Option Index)=some j → w j=true := by simp
    refine ⟨none,.head _,smaller h _ k,(absent ..).mpr ?_⟩
    rintro t ⟨e,m,n,l⟩
    exact (absent ..).mp a t ⟨e,m,below h _ k _ n,l⟩
  | some t =>
    obtain ⟨⟨e,m,n,rfl⟩,l⟩ := (first_iff ..).mp a
    have k : ∀ j, some (idx e)=some j → w j=true := by
      intro j eq
      obtain rfl := Option.some.inj eq
      exact n
    have pivot : some (idx e) ∈ pivots xs := .tail _ (List.mem_map.mpr ⟨e,m,rfl⟩)
    refine ⟨_,pivot,smaller h _ k,(first_iff ..).mpr ⟨⟨e,m,by simp [pick],rfl⟩,?_⟩⟩
    rintro u ⟨f,p,q,z⟩
    exact l _ ⟨f,p,below h _ k _ q,z⟩

def datesFor (xs : List Observation) :=
  ((pivots xs).filter fun i => permitted xs (pick xs i)).map fun i => first xs (pick xs i)

theorem complete (xs t) :
    t ∈ datesFor xs ↔ ∃ w, Possible xs w ∧ first xs w=t := by
  simp only [datesFor,List.mem_map,List.mem_filter,permitted_iff]
  constructor
  · rintro ⟨i,⟨_,p⟩,e⟩
    exact ⟨_,p,e⟩
  · rintro ⟨w,h,rfl⟩
    obtain ⟨i,m,q,g⟩ := representative h
    exact ⟨i,⟨m,q⟩,g⟩

theorem size (xs) : (pivots xs).length=xs.length+1 := by simp [pivots]

end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation
