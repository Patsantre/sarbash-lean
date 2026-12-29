import Dogma.SetoffApartPlan



set_option autoImplicit false
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane
open Foreign (Tender)
open Actor (Instruction instructs)

def fits (m : Moment) (t : Tender) (e : Item Actor.Order) :=
  instructs t.frame.principal (atSend m t).frame.proposal e

theorem instructions (m t e) : fits m t e=true ↔
    Instruction t.frame.principal (atSend m t).frame.proposal e :=
  Actor.instructions_iff ..

def Unchanged (m : Moment) (t : Tender) :=
  ∀ e ∈ t.frame.directions,
    Instruction t.frame.principal (atSend m t).frame.proposal e ↔
    Instruction t.frame.principal t.frame.proposal e

theorem unchanged (m : Moment) (t : Tender)
    (h : t.frame.proposal.time.through m=true) : Unchanged m t ↔
    ∀ e∈t.frame.directions, Instruction t.frame.principal (atSend m t).frame.proposal e →
      e.time.through t.frame.proposal.time=true := by
  constructor
  · intro u e i e1
    exact ((u e i).mp e1).2.2.2.2.2.1
  · intro u e i
    constructor
    · intro v
      have q := u e i v
      obtain ⟨a,b,c,d,f,_,g⟩ := v
      exact ⟨a,b,c,d,f,q,g⟩
    · rintro ⟨a,b,c,d,f,j,g⟩
      refine ⟨a,b,c,d,f,?_,g⟩
      change e.time.through m=true
      simp only [Moment.through_iff] at *
      omega

def stable (v : Reading) (paid : List (Item Delivery)) (m : Moment) (a : Term)
    (t : Tender) (r : Foreign.Reason) :=
  let h := t.frame.proposal.time
  h.through m && paid.all (fun e => e.time.earlier h) &&
    t.frame.directions.all (fun e => !fits m t e || e.time.through h) &&
    t.frame.intact && Foreign.usable t && decide (r ∈ Foreign.grounds v.parties t) &&
    usableCause a t.due r

def Stable (v : Reading) (paid : List (Item Delivery)) (m : Moment) (a : Term)
    (t : Tender) (r : Foreign.Reason) :=
  let h := t.frame.proposal.time
  h.through m=true ∧ (∀ e∈paid, e.time.earlier h=true) ∧
    (∀ e∈t.frame.directions, Instruction t.frame.principal (atSend m t).frame.proposal e → e.time.through h=true) ∧
    t.frame.intact=true ∧ Foreign.Proper t ∧ Foreign.Cause v.parties t r ∧
    (r=.overdue → a=.on t.due)

theorem stable_iff (v paid m a t r) : stable v paid m a t r=true ↔ Stable v paid m a t r := by
  have cond (x y : Bool) : (!x || y)=true ↔ (x=true → y=true) := by
    cases x <;> cases y <;> decide
  simp only [stable,Stable,Bool.and_eq_true,List.all_eq_true,cond,instructions,Foreign.usable_iff,
    decide_eq_true_eq,Foreign.grounds_iff,reason_iff,and_assoc]

def known (v : Reading) (b : Book) (r : Foreign.Reason) :=
  b.claims.delegated.any fun t => stable v b.paid b.claims.notice.time b.claims.passive.term t r

def Prior (v : Reading) (b : Book) (r : Foreign.Reason) :=
  ∃ t, b.claims.delegated=some t ∧ Stable v b.paid b.claims.notice.time b.claims.passive.term t r

theorem known_iff (v b r) : known v b r=true ↔ Prior v b r := by
  cases e : b.claims.delegated <;> simp [known,Prior,e,Option.any,stable_iff]

def records (v : Reading) (s : Size) (b : Book) (cut : Moment) :=
  (report v (trial b) .sent s cut).filter (fun z => known v b z.role)

theorem records_iff (v s b cut z) : z ∈ records v s b cut ↔
    Finding v (trial b) .sent s cut z ∧ Prior v b z.role := by
  simp [records,List.mem_filter,reported,known_iff]

theorem preserved (v s b cut z) (h : z ∈ records v s b cut) :
    z.balance.net=amount b.claims ∧
    z.balance.left+z.balance.net+z.balance.cash=b.original.units ∧
    z.balance.counter+z.balance.net=b.claims.active.b.units :=
  (conserved (List.mem_filter.mp h).1).2

theorem unserved (v s b cut) (h : b.claims.notice.what.received=none) :
    records v s b cut=[] := by
  simp [records,report,trial,h]


theorem identity (v paid m a t r) (h : Stable v paid m a t r) : Unchanged m t :=
  (unchanged m t h.1).mpr h.2.2.1

theorem old (v paid m a t r) (h : Apart.Stable v paid m a t r) :
    Stable v paid m a t r := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  intro e i k
  exact h.2.2.1 e i k.2.2.2.2.2.1

theorem oldPrior (v b r) (h : Apart.Prior v b r) : Prior v b r := by
  obtain ⟨t,i,g⟩ := h
  exact ⟨t,i,old _ _ _ _ _ _ g⟩

theorem keep (v s b cut z) (h : z ∈ Apart.records v s b cut) :
    z ∈ records v s b cut := by
  obtain ⟨f,p⟩ := (Apart.records_iff ..).mp h
  exact (records_iff ..).mpr ⟨f,oldPrior _ _ _ p⟩

end Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane
