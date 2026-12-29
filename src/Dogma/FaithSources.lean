import Dogma.FaithRent


set_option autoImplicit false
namespace Dogma.Faith.Sources
structure Reasons where
  principle : Bool
  enumerated : Bool
  byAuthor : Bool
  deriving DecidableEq, Repr

def reasons (c : Participation) (s : Stage) (x y : Person) : Reasons :=
  ⟨duty c literal s x y .general,
   general c x y && c.field==Sphere.obligation && applies literal.stages s,
   s==Stage.varying && duty c writer s x y .regard⟩

def answer (z : Reasons) := z.principle || z.enumerated || z.byAuthor

def Among (c : Participation) (x y : Person) :=
  c.field=.obligation ∧ Counterparts c x y

theorem principle (c s x y) :
    (reasons c s x y).principle=true ↔ c.field≠.outside ∧ Counterparts c x y := by
  simp [reasons,duty_iff]

theorem enumeration (c s x y) :
    (reasons c s x y).enumerated=true ↔ Among c x y ∧
      (s=.forming ∨ s=.performing ∨ s=.windingUp) := by
  cases s <;> cases h : c.field <;>
    simp [reasons,general,Among,Counterparts,reciprocal,literal,applies,h,and_assoc,or_assoc]

theorem writerOnChange (c s x y) :
    (reasons c s x y).byAuthor=true ↔ Among c x y ∧ s=.varying := by
  cases s <;> cases h : c.field <;>
    simp [reasons,Among,duty_iff,writer,Covered,h]

theorem oneDuty (c s x y) :
    answer (reasons c s x y)=duty c writer s x y .general := by
  rw [Bool.eq_iff_iff]
  simp only [answer,Bool.or_eq_true,principle,enumeration,writerOnChange,duty_iff,Among]
  cases h : c.field <;> simp [h,or_assoc]
  exact fun z => z.elim And.left And.left

theorem switched (c s x y) :
    reasons c s x y=reasons c s y x := by
  have g : general c x y=general c y x :=
    by simpa [duty] using in_both_directions c writer s x y .general
  simp only [reasons,g,in_both_directions c literal s x y,
    in_both_directions c writer s x y]

def lease (q : Unilateral.Question) :=
  reasons ⟨q.c.deal,q.c.first.id,q.c.second.id,.obligation⟩
    .varying q.c.first.id q.c.second.id

theorem stillApplies (v q b p n risk a) (h : Unilateral.propose v q b p n risk=some a) :
    lease q=⟨true,false,true⟩ ∧ a.2=risk := by
  have r := Unilateral.alsoDuty v q b p n risk a h
  refine ⟨?_,r.2.2.1⟩
  have w := r.1
  simp [Unilateral.faith,duty,writer,applies] at w
  simp [lease,reasons,duty,literal,writer,applies,w]

theorem stages :
    reasons examplePart .forming 10 20=⟨true,true,false⟩ ∧
    reasons examplePart .performing 20 10=⟨true,true,false⟩ ∧
    reasons examplePart .windingUp 10 20=⟨true,true,false⟩ ∧
    reasons examplePart .varying 10 20=⟨true,false,true⟩ ∧
    reasons examplePart .varying 10 30=⟨false,false,false⟩ ∧
    reasons {examplePart with field:=.otherCivil} .varying 10 20=⟨true,false,false⟩ ∧
    reasons {examplePart with field:=.outside} .forming 10 20=⟨false,false,false⟩ := by decide
end Dogma.Faith.Sources
