import Dogma.ChoiceTogether


set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Alternative.Abstain.Together

variable (h : History) (t : Moment) (r : Parts.Rules) (g : Parts.Trigger) (xs : List Event)

def forms := (earliests h t r g xs).map fun p => (p,status h t r xs p)

theorem forms_iff (p s) : (p,s)∈forms h t r g xs ↔
    Leading h t r g xs p ∧ StatusOf h t r xs p s := by
  simp [forms,List.mem_map,leads,status_iff]
  exact ⟨fun ⟨_,m,e,k⟩ => e ▸ And.intro m k,fun ⟨m,k⟩ => ⟨_,m,rfl,k⟩⟩

def choose :=
  (agree ((earliests h t r g xs).map (subject r))).bind fun f =>
    if baseOK h t r xs && checked h r g f.when then some f else none

structure Clear (f : Subject) : Prop where
  base : Base h t r xs
  complete : Checked h r g f.when
  witness : ∃ p,Leading h t r g xs p
  all : ∀ p,Leading h t r g xs p → subject r p=f

theorem choose_iff (f) : choose h t r g xs=some f ↔ Clear h t r g xs f := by
  simp only [choose,Option.bind_eq_some,mapAgree,leads,ite_some_none_eq_some,
    Bool.and_eq_true,base_iff,checked_iff]
  exact ⟨fun ⟨_,⟨x,y⟩,⟨b,c⟩,e⟩ => e ▸ Clear.mk b c x y,
    fun k => ⟨_,⟨k.witness,k.all⟩,⟨k.base,k.complete⟩,rfl⟩⟩

theorem beforeAny {f} (m : choose h t r g xs=some f) :
    f.which∈r.a.acts ∧ f.when.through t=true ∧ f.who=beforeChoice r.view.reading r.a f.when ∧
    (∀ q,Candidate h t r g xs q → f.when.through q.time=true) ∧
    (∀ p,Leading h t r g xs p ↔ Candidate h t r g xs p ∧ p.time=f.when) := by
  have c := (choose_iff ..).mp m
  obtain ⟨p,i⟩ := c.witness
  have e := c.all p i
  subst f
  obtain ⟨a,b⟩ := atStake _ _ _ _ _ _ i.1
  refine ⟨a,b,readyActor _ _ _ _ _ _ i.1,i.2,?_⟩
  intro q
  exact ⟨fun j => ⟨j.1,(equalTime _ _ _ _ _ j i).1⟩, fun ⟨j,v⟩ =>
    ⟨j,fun y u => by rw [v]; exact i.2 y u⟩⟩

theorem stays {f} (m : choose h t r g xs=some f) (u) (le : t.through u=true)
    (later : Base h u r xs) :
    choose h u r g xs=some f ∧ ∀ q,Leading h u r g xs q ↔ Leading h t r g xs q := by
  have c := (choose_iff ..).mp m
  obtain ⟨p,i⟩ := c.witness
  have eq := extended h t r g xs u c.base.1 le later.1 p i
  exact ⟨(choose_iff ..).mpr ⟨later,c.complete,⟨_,(eq _).mpr i⟩,
    fun q j => c.all q ((eq q).mp j)⟩,eq⟩

theorem reject {p q} (i : Leading h t r g xs p) (j : Leading h t r g xs q)
    (diff : p.act≠q.act) : choose h t r g xs=none := by
  cases e : choose h t r g xs with
  | none => rfl
  | some f =>
    have k := (choose_iff ..).mp e
    exact (diff (congrArg Subject.which ((k.all p i).trans (k.all q j).symm))).elim

theorem together_iff {p} (i : Leading h t r g xs p)
    (ok : Base h t r xs) (proof : Checked h r g p.time) :
    choose h t r g xs=some (subject r p) ↔ ∀ q,Leading h t r g xs q → q.act=p.act := by
  rw [choose_iff]
  constructor
  · intro k q j
    exact congrArg Subject.which (k.all q j)
  intro a
  refine ⟨ok,proof,⟨p,i⟩,?_⟩
  intro q j
  obtain ⟨tq,who⟩ := equalTime _ _ _ _ _ j i
  rw [subject,subject,tq,who,a q j]

def effect (p : Pick) := response r.a p (status h t r xs p)
def common :=
  match agree ((earliests h t r g xs).map (effect h t r xs)) with
  | some q => q
  | none => none

theorem common_iff (q) :
    common h t r g xs=some q ↔
      (∃ p,Leading h t r g xs p) ∧ ∀ p,Leading h t r g xs p →
        ∃ s, StatusOf h t r xs p s ∧ response r.a p s=some q := by
  have e : common h t r g xs=some q ↔
      agree ((earliests h t r g xs).map (effect h t r xs))=some (some q) := by
    unfold common
    cases agree ((earliests h t r g xs).map (effect h t r xs)) <;> simp
  simp only [e,mapAgree,leads,←status_iff,exists_eq_left',effect]

def answer :=
  match choose h t r g xs with
  | some _ => common h t r g xs
  | none => ask h t r g xs

theorem consequence {f} (e : choose h t r g xs=some f) (q) :
    answer h t r g xs=some q ↔ ∀ p,Leading h t r g xs p →
      ∃ s, StatusOf h t r xs p s ∧ response r.a p s=some q := by
  simp only [answer,e,common_iff]
  exact and_iff_right ((choose_iff ..).mp e).witness

theorem former {p} (e : inspect h t r g xs=some (.fixed p)) :
    choose h t r g xs=some (subject r p) ∧ answer h t r g xs=ask h t r g xs := by
  obtain ⟨b,c,i⟩ := (exercised ..).mp e
  obtain ⟨m,u⟩ := atFront h t r g xs p i
  have k := (choose_iff h t r g xs (subject r p)).mpr
    ⟨b,c,⟨p,m⟩,fun q j => congrArg (subject r) (u q j)⟩
  have eq : agree ((earliests h t r g xs).map (effect h t r xs))=some (effect h t r xs p) :=
    (mapAgree ..).mpr ⟨⟨_,(leads ..).mpr m⟩,fun q t =>
      congrArg (effect h _ r xs) (u q ((leads ..).mp t))⟩
  exact ⟨k,by simp only [answer,k,common,eq,ask,e,effect]⟩

theorem unused {x} (e : inspect h t r g xs=some (.power x)) :
    choose h t r g xs=none ∧ answer h t r g xs=some (.selectOne x) := by
  have no := ((power ..).mp e).2.2.1
  have emp : choose h t r g xs=none := by
    cases k : choose h t r g xs with
    | none => rfl
    | some f =>
      obtain ⟨p,a⟩ := ((choose_iff ..).mp k).witness
      exact (no p a.1).elim
  exact ⟨emp,by simp only [answer,emp,ask,e]⟩

end Dogma.Alternative.Abstain.Together
