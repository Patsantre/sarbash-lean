import Dogma.BankLeavesLink



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Guarantee.BankLeaves.Act
open Obligations.IndependentGuarantee.Commencement

theorem replies {α : Type} (op : α → Entry Key Person → α) (w : α)
    (neutral : ∀ a e, follow e = true → op a e = a) (xs : List (Entry Key Person)) :
    (xs.filter follow).foldl op w=w := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases h : follow e with
    | false => simpa [h] using ih
    | true => simp [List.filter_cons,h,List.foldl,neutral _ _ h,ih]

def docket (x : Act) (s : Reading) (c : TimeData) : History Key Person :=
  {entries:=x.step :: c.replies.filter follow,
   completeThrough:=some (.endOfDay c.untilDay),designated:=x.persons s}

theorem used (x : Act) (s c) : (x.clock s c).issueHistory=some (x.docket s c) := rfl

theorem noRepeat (x : Act) (s : Reading) (c : TimeData) (i w q) :
    (x.docket s c).release i w q=(x.docket s {c with replies:=[]}).release i w q := by
  simp only [History.release,History.first,docket,List.filter_nil,List.foldl]
  rw [replies]
  intro v e h
  obtain ⟨a,b⟩ := noExit e h
  simp [a,b]

theorem fromMember {α : Type} [DecidableEq α] {e : α} {ys : List α} (m : e ∈ ys) :
    ys.contains e=true := List.elem_eq_true_of_mem m

theorem released {x : Act} {s t d} (h : x.left s t=some d)
    {g p b} (gg : d.text.guarantor=some g) (pp : d.text.principal=some p)
    (bb : d.text.beneficiary=some b) (c : TimeData) (full : t.day ≤ c.untilDay) :
    (x.docket s c).release d.text.id ⟨g,b,p⟩ (.atMoment ⟨t.day,t.pos⟩)=
      .ok (some x.step.atTime) := by
  rw [noRepeat]
  obtain ⟨_,⟨_,v,id,_,_,_,_,_,time⟩,_⟩ := (left_iff ..).mp h
  obtain ⟨j,k,who,m⟩ := qualifies h gg pp bb
  have other : x.step.recipient≠x.step.sender := j.symm ▸ k
  have step : x.step.atTime.day<t.day ∨
       x.step.atTime.day=t.day ∧ x.step.atTime.withinDay≤t.pos :=
    (Moment.through_iff ..).mp time
  have day : x.step.atTime.day ≤ t.day := by omega
  have action : (decide (x.step.action=.dispatched) ||
      decide (x.step.action=.handedOver))=true := by simp [m]
  subst g
  simp only [History.release,History.first,docket,List.filter_nil,List.foldl]
  have u := Nat.le_trans day full
  have arrived : (Stamp.exact x.step.atTime).reached (.atMoment ⟨t.day,t.pos⟩)=.ok true := by
    rcases step with a|⟨a,b⟩
    · simp [Stamp.exact,Stamp.reached,When.day,Nat.ne_of_lt a,a]
    · simp [Stamp.exact,Stamp.reached,When.day,a,b]
  have done (z : Obligations.Surety.Moment) (d : z.day≤c.untilDay) :
      (When.endOfDay c.untilDay).covers (.atMoment z)=true := by
    by_cases e : c.untilDay=z.day
    · simp [When.covers,When.day,e]
    · simp [When.covers,When.day,e,show z.day<c.untilDay by omega]
  have today := done ⟨t.day,t.pos⟩ full
  have early := done x.step.atTime u
  simp [v,id,When.day,day,other,action,Ne.symm other]
  all_goals
    split
    · next t' h' =>
      have eq : x.step.atTime=t' := by
        split at h'
        · exact Option.some.inj h'
        · contradiction
      subst t'
      by_cases eq : (When.atMoment x.step.atTime).covers (.atMoment ⟨t.day,t.pos⟩)=true <;>
        simp [eq,Option.any,today,early,arrived] <;> rfl
    · next no =>
      exfalso
      apply no x.step.atTime
      split
      · rfl
      · next bad =>
        rcases who with a|a|a
        · exact bad (Or.inl (Or.inl a))
        · exact bad (Or.inl (Or.inr a))
        · exact bad (Or.inr (fromMember a))


end Dogma.Guarantee.BankLeaves.Act
