import Dogma.CareRecord



set_option autoImplicit false
namespace Dogma.Redress.Fault.Conduct.Notes

def summarize (es : List Evidence) :=
  if es.any (· == Evidence.conflict) then Evidence.conflict
  else if es.any (· == Evidence.no) then .no
  else if es.all (· == Evidence.yes) then .yes else .unknown

theorem every (es) : summarize es=.yes ↔ ∀ e∈es,e=Evidence.yes := by
  unfold summarize
  by_cases q : ∀ e∈es,e=Evidence.yes
  · have m : Evidence.no ∉ es := fun b => by have := q _ b; contradiction
    have n : Evidence.conflict ∉ es := fun b => by have := q _ b; contradiction
    simp [q,m,n,List.all_eq_true]
  · split <;> simp [q,List.all_eq_true]
    split <;> simp [q,List.all_eq_true]

def part (z : Setting) (a : Archive) (t : Moment) (ds : List Need) (k : Element) :=
  summarize ((ds.filter (fun d => d.detail==k)).map (fun d => evidence z a d t))

theorem each (z a t ds k) : part z a t ds k=.yes ↔
    ∀ d∈ds,d.detail=k → evidence z a d t=.yes := by
  simp [part,every,List.mem_map,List.mem_filter]
  constructor
  · intro h d p q;exact h _ d p q rfl
  · rintro h _ d p q rfl;exact h d p q

def decisions (z : Setting) (a : Archive) (t : Moment) (ds : List Need) : Review :=
  ⟨⟨t,part z a t ds .attention⟩,⟨t,part z a t ds .step⟩⟩

theorem together (z a t ds) : care (decisions z a t ds) t=.yes ↔
    ∀ d∈ds,evidence z a d t=.yes := by
  have s : t.through t=true := (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  rw [proper]
  simp only [decisions,visible,s,if_true,each]
  exact ⟨fun ⟨h,k⟩ d p => by
    cases e : d.detail
    · exact h d p e
    · exact k d p e,
    fun h => ⟨fun d p _ => h d p,fun d p _ => h d p⟩⟩

structure Dispute where
  standardOfCare : Setting
  archive : Archive
  facts : Facts
  wrongful : Finding
  grade : Option (Moment × Degree)
  events : List Event
  close : Option Moment

def file (x : Dispute) (ds : List Need) (t : Moment) : File :=
  ⟨x.facts,x.standardOfCare.i,x.wrongful,x.grade,
    decisions x.standardOfCare x.archive (Fault.record x.close t) ds,x.events,x.close⟩

def files (x : Dispute) (t : Moment) :=
  if wellFormed x.archive (Fault.record x.close t) then
    (alternatives x.standardOfCare).map fun z => (z.1,file x z.2 t)
  else []

theorem chosen (x t b f) : (b,f)∈files x t ↔
    wellFormed x.archive (Fault.record x.close t)=true ∧
    ∃ ds,(b,ds)∈alternatives x.standardOfCare ∧ file x ds t=f := by
  cases e : wellFormed x.archive (Fault.record x.close t) <;> simp [files,e,List.mem_map]
  constructor
  · rintro ⟨⟨_,ds⟩,k,rfl,w⟩; exact ⟨ds,k,w⟩
  rintro ⟨ds,k,w⟩;exact ⟨(b,ds),k,rfl,w⟩

theorem regime (u x t b f) (k : (b,f)∈files x t) :
    f.breach=x.standardOfCare.i ∧
      standard u f.facts f.breach.event=standard u x.facts x.standardOfCare.i.event ∧
      f.grade=x.grade := by
  obtain ⟨_,_,_,rfl⟩ := (chosen ..).mp k
  exact ⟨rfl,rfl,rfl⟩

theorem available (x t b f) (k : (b,f)∈files x t) :
    Ground.effort f t=.yes ↔
      ∀ d∈requires x.standardOfCare b,
        evidence x.standardOfCare x.archive d (Fault.record x.close t)=.yes := by
  obtain ⟨_,ds,q,rfl⟩ := (chosen ..).mp k
  obtain ⟨_,_,rfl⟩ := (choices ..).mp q
  exact together ..

theorem certified (x t b f) (k : (b,f)∈files x t) (h : Ground.effort f t=.yes) :
    ∀ d∈requires x.standardOfCare b, did x.standardOfCare x.archive d (Fault.record x.close t)=true ∧
      ∃ p∈x.archive.notes,p.time.through (Fault.record x.close t)=true ∧
        linked x.standardOfCare d p=true ∧ weight p (Fault.record x.close t)=.yes := by
  intro d m
  have a := (available _ _ _ _ k).mp h d m
  obtain ⟨p,c,j,l,g,e,y,v,w,_⟩ := relies _ _ _ _ a
  exact ⟨List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨y,v⟩,w⟩,p,c,j,l,g⟩

def judge (u v) (x : Dispute) (t : Moment) :=
  (files x t).map fun z =>
    (z.1,Ground.effort z.2 t,resolve u v z.2 t,observedBearer u z.2 t,bearsBurden u v z.2 t)

theorem outcome (u v x t b e r who risk) :
    (b,e,r,who,risk)∈judge u v x t ↔
      ∃ f,(b,f)∈files x t ∧ Ground.effort f t=e ∧ resolve u v f t=r ∧
        observedBearer u f t=who ∧ bearsBurden u v f t=risk := by
  simp only [judge,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,f⟩,m,rfl,w⟩;exact ⟨f,m,w⟩
  rintro ⟨f,m,w⟩;exact ⟨(b,f),m,rfl,w⟩

end Dogma.Redress.Fault.Conduct.Notes
