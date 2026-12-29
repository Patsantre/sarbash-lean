import Dogma.ElectionArchive
import Dogma.OptionalMenu



set_option autoImplicit false
namespace Dogma.Alternative.Returned

theorem authority (v a t xs p i) (later : Moment.earlier a.deadline t=true)
    (away : holder v.reading a ≠ a.d) :
    maySelect v a t xs p i=true ↔ Well a t xs ∧ (∀ y ∈ xs, ¬ Effective v a t y) ∧
      p=a.d ∧ i∈a.acts := by
  have no : t.through a.deadline=false := by
    simp only [Moment.before_iff] at later
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Moment.through_iff] at h
    omega
  rw [may_iff]
  simp [beforeChoice,no,passes,away,eq_comm (a:=a.d)]

def supply (a : Case) (i : Act) (t : Moment) (key : Key) : Event :=
  ⟨key,a.deal,t,⟨a.debt,a.d,i,.conduct ⟨a.debt,a.d,a.k,i.object,i.units⟩⟩⟩

theorem material (v a t xs i key)
    (may : maySelect v a t xs a.d i=true) :
    can v a t (supply a i t key)=true ↔ i.mode=.doAct := by
  obtain ⟨⟨ok,beg,_,_⟩,_,who,act⟩ := (may_iff ..).mp may
  have size := ok.2.2.2.2.1 i act
  have whenDue : t.through t=true := by simp [Moment.through]
  rw [can_iff]
  simp [Effective,supply,beg,whenDue,who,ok,act,Expressed,Qualifies,owes,Owes,delivery,size]

theorem next {v a t x} (xs : List Event) (none : ∀ y ∈ xs, ¬ Effective v a t y)
    (yes : can v a t x=true) : (xs++[x]).find? (can v a t)=some x := by
  induction xs with
  | nil => simp [List.find?_cons,yes]
  | cons y ys ih =>
    have no : can v a t y=false := by
      exact Bool.eq_false_iff.mpr (fun h => none y (by simp) ((can_iff ..).mp h))
    simpa [List.find?_cons,no] using ih (fun z m => none z (by simp [m]))

theorem byDelivery (v a t xs i key)
    (may : maySelect v a t xs a.d i=true) (pos : i.mode=.doAct)
    (ord : Trace.Admissible (xs++[supply a i t key])) :
    state v a t (xs++[supply a i t key])=some (.fixed (supply a i t key)) ∧
    result v a t (xs++[supply a i t key])=some .discharged := by
  obtain ⟨⟨ok,beg,_,dates⟩,none,_,act⟩ := (may_iff ..).mp may
  have size := ok.2.2.2.2.1 i act
  have win := (first_iff _ _ _ _ _ ord).mp
    (next xs none ((material _ _ _ _ _ key may).mpr pos))
  have valid : (xs++[supply a i t key]).all coherent=true := by
    suffices h : ∀ ys : List Event, ys.all coherent=true →
        (ys++[supply a i t key]).all coherent=true from h xs dates
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      simp only [List.cons_append,List.all_cons,Bool.and_eq_true]
      exact fun h => ⟨h.1,ih h.2⟩
  have fixed := (fixed_iff ..).mpr
    (And.intro (show Well a t (xs++[supply a i t key]) from
       ⟨ok,beg,ord,valid⟩) win)
  refine ⟨fixed,(discharged_iff ..).mpr ⟨_,fixed,_,win.1,?_⟩⟩
  simp [Performed,supply,Moment.through,Qualifies,owes,Owes,delivery,size,pos]

end Dogma.Alternative.Returned
