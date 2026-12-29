import Dogma.LateMoneyJoin
import Dogma.PerformanceCompletion

set_option autoImplicit false




namespace Dogma.Redress.Release.PlaceRelease

open JointAnswer (Terms Check Report Pair Specified Settled compatible book fromMoney)

def place (f : Accepted.File) : Evidence :=
  (Quality.inspect .alternative f.order f.goods).place

def WrongPlace (f : Accepted.File) : Prop :=
  (∃ n, Standard.Allowed .alternative f.order.atPlace n) ∧
    ¬ Standard.Allowed .alternative f.order.atPlace f.goods.place

theorem place_yes_iff (f) : place f = .yes ↔
    Standard.Allowed .alternative f.order.atPlace f.goods.place :=
  Standard.correct_iff ..

theorem place_conflict_iff (f) : place f = .conflict ↔
    f.order.atPlace ≠ [] ∧ ¬∃ n, Standard.Allowed .alternative f.order.atPlace n :=
  Standard.clash_iff ..

theorem place_unknown_iff (f) : place f = .unknown ↔ f.order.atPlace = [] := by
  change Standard.response .. = _ ↔ _
  unfold Standard.response
  cases f.order.atPlace <;> simp [List.isEmpty]
  split <;> try simp
  split <;> simp

theorem place_no_iff (f) : place f = .no ↔ WrongPlace f := by
  have pos : (∃ n, Standard.Allowed .alternative f.order.atPlace n) ↔
      f.order.atPlace ≠ [] ∧ place f ≠ .conflict := by
    rw [Ne, Ne, place_conflict_iff]
    constructor
    · rintro ⟨n,h⟩
      have ne : f.order.atPlace ≠ [] := by
        rw [← Standard.possible_iff] at h
        intro e
        rw [e] at h
        exact List.not_mem_nil _ h
      exact ⟨ne,fun a => a.2 ⟨n,h⟩⟩
    · rintro ⟨ne,h⟩
      exact Classical.byContradiction (fun g => h ⟨ne,g⟩)
  rw [WrongPlace,pos,← place_yes_iff,Ne,← place_unknown_iff]
  cases place f <;> decide

def Deviation (f : Accepted.File) : Prop :=
  (f.order.due.earlier f.goods.act.time = true ∨ f.faulty = true) ∨ WrongPlace f



def grade (f : Accepted.File) : Evidence :=
  if Accepted.late f || f.faulty then .no else place f

theorem grade_no_iff (f) : grade f = .no ↔ Deviation f := by
  simp only [grade,Deviation,Accepted.late,← place_no_iff,Bool.or_eq_true]
  split <;> simp_all

theorem grade_yes_iff (f t) (h : Accepted.Frame f t) :
    grade f = .yes ↔ Accepted.Proper f := by
  obtain ⟨a,b,c,_⟩ := h
  have time : ¬f.order.due.earlier f.goods.act.time = true ↔
      f.goods.act.time.through f.order.due = true := by
    rw [Moment.before_iff,Moment.through_iff]
    omega
  simp only [Accepted.Proper,Quality.Exact,a,b,c,true_and,← Moment.through_iff,
    ← time,← place_yes_iff,grade,Accepted.late]
  by_cases l : f.order.due.earlier f.goods.act.time = true <;>
    by_cases q : f.faulty = true <;> simp [l,q,Bool.eq_false_iff]

theorem improper (f t) (h : Accepted.Frame f t) (bad : Deviation f) :
    ¬ Accepted.Proper f := by
  rw [← grade_yes_iff f t h,(grade_no_iff f).mpr bad]
  decide



theorem proper_delivery (f t) (h : Accepted.Frame f t) (a : f.otherGround = false) :
    Accepted.State.ended ∈ Accepted.Completion.read .delivery f t ↔ grade f = .yes := by
  have time : f.goods.act.time.through t = true := by
    obtain ⟨_,_,_,_,_,_,_,_,l,u,_⟩ := h
    rw [Moment.before_iff] at l
    rw [Moment.through_iff] at u ⊢
    omega
  rw [Accepted.Completion.direct,grade_yes_iff f t h]
  simp only [a,time,true_and]



def check (i : Option Terms) (f : Accepted.File) (t : Moment) : Check :=
  let old := JointAnswer.check i f t
  if old = .outside ∧ place f = .no then
    match i with
    | none => .missingAssessment
    | some s =>
      if !compatible s f then .mismatched
      else if s.scope == .conflict || f.decision.what.finalReceipt == .conflict
        then .contradiction
      else .ok
  else old

def Eligible (s : Terms) (f : Accepted.File) (t : Moment) : Prop :=
  Accepted.Frame f t ∧ f.otherGround = false ∧ Deviation f ∧
    Specified s f ∧ s.scope ≠ .conflict ∧ f.decision.what.finalReceipt ≠ .conflict

theorem outside_iff (i f t) : JointAnswer.check i f t = .outside ↔
    Accepted.Frame f t ∧ f.otherGround = false ∧
      ¬(f.order.due.earlier f.goods.act.time = true ∨ f.faulty = true) := by
  have through (h : Accepted.Frame f t) : f.decision.time.through t = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,b,_⟩ := h
    exact b
  by_cases g : Accepted.Frame f t
  · cases i <;> simp [JointAnswer.check,through g,(Accepted.entered_iff ..).mpr g,
      g,Accepted.late]
    all_goals repeat' split
    all_goals simp_all
  · have n : Accepted.entered f t = false := Bool.eq_false_iff.mpr
      (fun ok => g ((Accepted.entered_iff ..).mp ok))
    simp [JointAnswer.check,n,g]
    split <;> decide

theorem check_iff (s f t) : check (some s) f t = .ok ↔ Eligible s f t := by
  simp only [check]
  split
  · next h =>
    obtain ⟨fr,other,_⟩ := (outside_iff ..).mp h.1
    have d : Deviation f := .inr ((place_no_iff ..).mp h.2)
    simp [Eligible,fr,other,d,← JointAnswer.compatible_iff]
    split <;> simp_all
  · next h =>
    rw [JointAnswer.check_iff]
    rw [outside_iff,place_no_iff] at h
    constructor
    · rintro ⟨fr,o,b,rest⟩
      exact ⟨fr,o,.inl b,rest⟩
    · rintro ⟨fr,o,b,rest⟩
      refine ⟨fr,o,?_,rest⟩
      exact Classical.byContradiction (fun no => h ⟨⟨fr,o,no⟩,b.resolve_left no⟩)



def study (v : Accepted.View) (i : Option Terms) (f : Accepted.File) (t : Moment) : Report :=
  let k := check i f t
  match i with
  | some s =>
    if k = .ok then
      ⟨.ok,some (book s f),some (fromMoney s f),
       (Accepted.answers v f t).bind fun a => (fromMoney s f).options.map (Pair.mk a)⟩
    else ⟨k,none,none,[]⟩
  | none => ⟨k,none,none,[]⟩

theorem status (v i f t) : (study v i f t).status = check i f t := by
  cases i <;> simp only [study]
  split <;> simp_all

theorem unchanged (v i f t)
    (h : JointAnswer.check i f t ≠ .outside ∨ place f ≠ .no) :
    study v i f t = JointAnswer.study v i f t := by
  have eq : check i f t = JointAnswer.check i f t := by
    dsimp only [check]
    rw [if_neg (fun k => h.elim (· k.1) (· k.2))]
  cases i <;> simp only [study,JointAnswer.study,eq,JointAnswer.alternatives]
  split <;> simp_all

theorem legacy (v i f t) (h : Accepted.late f = true ∨ f.faulty = true) :
    study v i f t = JointAnswer.study v i f t :=
  unchanged v i f t (.inl (fun n => ((outside_iff ..).mp n).2.2 h))

theorem old_admission (s f t) :
    JointAnswer.Admitted s f t ↔
    Eligible s f t ∧ (Accepted.late f = true ∨ f.faulty = true) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,b,.inl c,d⟩,c⟩
  · rintro ⟨⟨a,b,_,d⟩,c⟩
    exact ⟨a,b,c,d⟩

theorem added_iff (s f t) :
    Eligible s f t ∧ ¬JointAnswer.Admitted s f t ↔
    Accepted.Frame f t ∧ f.otherGround = false ∧ Accepted.late f = false ∧
    f.faulty = false ∧ WrongPlace f ∧ Specified s f ∧ s.scope ≠ .conflict ∧
    f.decision.what.finalReceipt ≠ .conflict := by
  rw [old_admission]
  constructor
  · rintro ⟨h,n⟩
    have q := fun a => n ⟨h,a⟩
    exact ⟨h.1,h.2.1,Bool.eq_false_iff.mpr (fun l => q (.inl l)),
      Bool.eq_false_iff.mpr (fun b => q (.inr b)),h.2.2.1.resolve_left q,h.2.2.2⟩
  · rintro ⟨a,b,l,q,d,e⟩
    exact ⟨⟨a,b,.inr d,e⟩,by simp [l,q]⟩



def Together (v : Accepted.View) (s : Terms) (f : Accepted.File) (t : Moment) (p : Pair) :=
  Eligible s f t ∧ Accepted.Lawful v f t p.act ∧
  ∃ e, s.scope.allows e = true ∧
    (p.paymentReleases = true ↔ s.rule = .replace ∧ Settled s f ∧ e = true)

theorem product_iff (v s f t p) :
    p ∈ (study v (some s) f t).cases ↔ Eligible s f t ∧
      p.act ∈ Accepted.answers v f t ∧ (fromMoney s f).allows p.paymentReleases = true := by
  simp only [study]
  split
  · next ok =>
    rw [Joint.collect,and_iff_right ((check_iff ..).mp ok)]
    constructor
    · rintro ⟨a,m,n⟩
      obtain ⟨b,j,rfl⟩ := List.mem_map.mp n
      exact ⟨m,(Evidence.option_iff ..).mp j⟩
    · rintro ⟨m,n⟩
      exact ⟨_,m,List.mem_map.mpr ⟨_,(Evidence.option_iff ..).mpr n,rfl⟩⟩
  · next no => simp [← check_iff,no]

theorem study_iff (v s f t p) :
    p ∈ (study v (some s) f t).cases ↔ Together v s f t p := by
  rw [product_iff,Accepted.answer_iff,Together]
  exact and_congr_right fun h => and_congr_right fun _ => JointAnswer.cause s f t h.1 _

end Dogma.Redress.Release.PlaceRelease
