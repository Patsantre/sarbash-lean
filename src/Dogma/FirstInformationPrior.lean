import Dogma.FirstInformationReport
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation

theorem recorded (r d e) :
    e ∈ pool r d ∧ e.learned=.yes ↔ e ∈ history d ∧ known r d e=true := by
  simp only [pool,List.mem_filter,Joint.append,List.mem_map,history]
  constructor
  · rintro ⟨⟨m,k⟩,y⟩
    have same : {e with learned:=.yes}=e := by cases e; simp_all
    refine ⟨m.imp id ?_,?_⟩
    · rintro ⟨a,⟨b,_⟩,g⟩
      exact ⟨a,b,g⟩
    · unfold relevant at k
      rwa [same] at k
  · rintro ⟨m,k⟩
    have y : e.learned=.yes := by
      simp only [known,Bool.and_eq_true,beq_iff_eq] at k
      exact k.1.1.2
    have same : {e with learned:=.yes}=e := by cases e; simp_all
    refine ⟨⟨m.imp id ?_,?_⟩,y⟩
    · rintro ⟨a,b,rfl⟩
      have j : a.aboutEnd=true := by
        cases u : a.aboutEnd <;> simp_all [expressed]
      exact ⟨a,⟨b,j⟩,rfl⟩
    · unfold relevant
      rwa [same]

theorem earliestRecord (r d t) :
    Point (pool r d) (base (pool r d)) t ↔ At r d t := by
  constructor
  · rintro ⟨e,_,k,rfl⟩
    obtain ⟨a,p,y,g⟩ := (forced ..).mp k
    have f := (recorded ..).mp ⟨p,y⟩
    exact ⟨a,f.1,f.2,congrArg Prod.fst g⟩
  · rintro ⟨e,m,k,rfl⟩
    obtain ⟨a,y⟩ := (recorded ..).mpr ⟨m,k⟩
    exact ⟨e,a,(forced ..).mpr ⟨e,a,y,rfl⟩,rfl⟩

theorem prior {r d v f z} (k : assess r d v f=some z)
    (consistent : ∃ w, Possible (pool r d) w) :
    ∃ t b, observe r d=some (.duty t) ∧ f t=some b ∧
      Responds r d v f ⟨.duty t,some b,some z⟩ := by
  obtain ⟨t,b,a,h,c,g,_,m,rfl⟩ := (assessment ..).mp k
  obtain ⟨p,j,h1,h2⟩ := (duty_iff ..).mp a
  obtain ⟨w,ok⟩ := consistent
  have min := smaller ok none (by simp)
  have low : pick (pool r d) none = base (pool r d) := by funext y; simp [pick]
  rw [low] at min
  refine ⟨t,b,a,h,(decided ..).mpr ⟨⟨p,g,c⟩,j,⟨_,min,?_⟩,h,m,rfl⟩⟩
  simp only [FirstAt,earliestRecord]
  exact ⟨h1,h2⟩

theorem incompatibility {xs : List Observation} {e f : Observation} (h : e∈xs) (k : f∈xs)
    (equal : idx e=idx f)
    (evidence : e.learned.meet f.learned=.conflict) :
    ¬ ∃ w, Possible xs w := by
  rintro ⟨w,ok⟩
  have x := ok e h
  rw [equal] at x
  have both := (Evidence.meet_iff ..).mpr ⟨x,ok f k⟩
  rw [evidence] at both
  contradiction

theorem fact {r d v f t b z} (h : Responds r d v f ⟨.duty t,some b,some z⟩) :
    Ended r d.file t ∧ t.through d.file.source.cut=true ∧ t.through b=true := by
  obtain ⟨_,_,⟨_,_,⟨e,k,_,rfl⟩,_⟩,_,le,_⟩ := (decided ..).mp h
  obtain ⟨_,_,_,m,n⟩ := (belongs ..).mp k
  simp only [Moment.inside,Bool.and_eq_true] at m
  exact ⟨implies _ _ _ _ n,m.2,le⟩

theorem on_time (r d v f t b) :
    Responds r d v f ⟨.duty t,some b,some .onTime⟩ ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      (∃ w, Possible (pool r d) w ∧ FirstAt r d w t) ∧
      f t=some b ∧ t.through b=true ∧
      ∃ m ∈ d.letters, known r d (expressed m)=true ∧
        m.recipient=(text d.file.source).parties.principal ∧
        (∀ a, m.received=some a → m.sent.through a=true) ∧
        ∃ a, time v m=some a ∧ a.through d.file.source.cut=true ∧ a.through b=true := by
  rw [decided,←rightTime]
  cases h : onTime r d v b <;> simp [status,h] <;> repeat' first | split | simp_all

end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation
