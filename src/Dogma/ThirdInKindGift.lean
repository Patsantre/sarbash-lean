import Dogma.ThirdInKind




set_option autoImplicit false
namespace Dogma.ThirdInKind
open Replacement InnerGift GiftSeries

structure Report extends InnerGift.Result where
  gift : Stage
  deriving Repr, DecidableEq

def Report.out (z : Report) : GiftSeries.Receipt :=
  ⟨outside z.after,z.required,z.quotation⟩

def valid (b : Book) (q : Request) :=
  check (outside b) q && different b && supported b q.f q.reason &&
    (clear q.f || attempt q) && Benefit.agrees q.benefit q.f

structure Admissible (b : Book) (q : Request) : Prop where
  observation : Observed (outside b) q
  positions : Distinct b
  support : Support b q.f q.reason
  reason : Clear q.f ∨ Attempt q
  reports : Benefit.Compatible q.benefit q.f

theorem valid_iff (b q) : valid b q=true ↔ Admissible b q := by
  simp only [valid,Bool.and_eq_true,check_iff,different_iff,support_iff,
    Bool.or_eq_true,clear_iff,attempt_iff,Benefit.agrees_iff,and_assoc]
  exact ⟨fun ⟨a,d,s,k,r⟩ => ⟨a,d,s,k,r⟩,
    fun h => ⟨h.observation,h.positions,h.support,h.reason,h.reports⟩⟩

variable {b : Book} {q : Request} {z : Report}

theorem ready_old : Ready b q ∧ (Goods q ∨ Money q) ↔ Admissible b q ∧ Clear q.f := by
  constructor
  · rintro ⟨h,k⟩
    have f := h.valid
    exact ⟨⟨⟨k,h.debt,h.receipt,h.seen,h.history,h.distinct,
      f.1,f.2.1,f.2.2.2.2.2.2⟩,h.positions,h.support,.inl f,h.benefit⟩,f⟩
  rintro ⟨h,c⟩
  have a := h.observation
  exact ⟨⟨h.positions,a.debt,a.receipt,a.seen,a.history,a.distinct,c,h.reports,h.support⟩,a.kind⟩

theorem post_spec (h : Admissible b q) (a) : post b q.f=a ↔ Posted b q.f a := by
  rcases h.reason with c|⟨_,_,o⟩
  · exact post_iff _ _ _ (ready_old.mpr ⟨h,c⟩).1
  have zero : debit q.f=0 := by simp [debit,o.2.2.2.2.2.2.1]
  have d : b.principal=q.f.bond := h.observation.debt
  have le : q.f.paid ≤ b.principal.units := d.symm ▸ (paid_bounds _ h.observation.facts.1).2
  unfold post Posted
  rw [zero,Nat.sub_zero]
  constructor
  · rintro rfl
    exact ⟨_,_,Nat.sub_add_cancel le,rfl,rfl⟩
  rintro ⟨n,m,i,j,rfl⟩
  rw [show b.principal.units-q.f.paid=n by omega,show m=face b by omega]

theorem assessment (h : Admissible b q) (s) :
    inner q .explanation=s ↔ Assessment q s := by
  rcases h.reason with c|⟨w,r,o⟩
  · have n : ¬Attempt q := fun ⟨_,_,k⟩ => k.invalid.1 c
    simp only [inner,Assessment,c,n,true_and,false_and,or_false,explained_iff _ _ _ _ c]
  have t : Attempt q := ⟨w,r,o⟩
  simp [inner,Assessment,o.invalid.1,t,o.invalid.2.2.2.2,eq_comm]



def run (b : Book) (q : Request) : Option Report :=
  if valid b q then some ⟨⟨post b q.f,Foreign.must q.parties q.f.t,
    quote q,inner q .explanation⟩,stage q⟩ else none

def ReadingOf (b : Book) (q : Request) (z : Report) :=
  Admissible b q ∧ Posted b q.f z.after ∧
  (z.required=true ↔ Foreign.Proper q.f.t ∧ ∃ r, Foreign.Cause q.parties q.f.t r) ∧
  Quoted q.f q.limits q.terms z.quotation ∧ Assessment q z.explanation ∧ stage q=z.gift

theorem run_iff (b q z) : run b q=some z ↔ ReadingOf b q z := by
  unfold run
  split
  · next yes =>
    have h := (valid_iff ..).mp yes
    rcases z with ⟨⟨_,_,_,_⟩,_⟩
    simp only [Option.some.injEq,Report.mk.injEq,InnerGift.Result.mk.injEq,ReadingOf,
      and_iff_right h,post_spec h,quoted h.observation,assessment h,← Foreign.required_iff,and_assoc]
    have eq (x y : Bool) : x=y ↔ (y=true ↔ x=true) := by cases x <;> cases y <;> decide
    rw [eq (Foreign.must ..)]
  · next no => simp [ReadingOf,← valid_iff,no]

theorem rejected_iff (b q) : run b q=none ↔ ¬ Admissible b q := by
  simp [run,← valid_iff]

theorem projects (u : run b q=some z) : receive (outside b) q=some z.out := by
  have h := ((run_iff ..).mp u).1
  simp only [run,(valid_iff ..).mpr h,if_true,Option.some.injEq] at u
  rw [← u,receive,(check_iff ..).mpr h.observation,if_pos rfl]
  rfl

theorem legacy_iff (b q r) : step b q=some r ∧ (Goods q ∨ Money q) ↔
    ∃ z, run b q=some z ∧ Clear q.f ∧ z.toResult=r := by
  rw [step_iff]
  constructor
  · rintro ⟨⟨h,p,d,v,x⟩,k⟩
    have a := (ready_old.mp ⟨h,k⟩).1
    exact ⟨⟨r,stage q⟩,(run_iff ..).mpr ⟨a,p,d,v,.inl ⟨h.valid,x⟩,rfl⟩,h.valid,rfl⟩
  rintro ⟨s,u,c,rfl⟩
  obtain ⟨h,p,d,v,x,_⟩ := (run_iff ..).mp u
  obtain ⟨a,k⟩ := ready_old.mpr ⟨h,c⟩
  exact ⟨⟨a,p,d,v,(explained_iff _ _ _ _ c).mp ((assessment h _).mpr x)⟩,k⟩

def fromCash (r : Row) : Report := ⟨r.toResult,r.gift⟩

theorem record_iff (b q z) :
    (record b q q.benefit).map fromCash=some z ↔ run b q=some z ∧ Money q := by
  have ok : qualifies b q q.benefit=true ↔ valid b q=true ∧ Money q := by
    rw [qualifies_iff,valid_iff]
    exact ⟨fun h =>
      let a := (cash_domain ..).mp h.payment
      ⟨⟨a.1,h.positions,h.support,h.kind,h.agrees⟩,a.2⟩,
      fun ⟨h,m⟩ => ⟨(cash_domain ..).mpr ⟨h.observation,m⟩,h.positions,h.support,h.reason,h.reports⟩⟩
  by_cases m : Money q
  · simp only [record,ok,m,and_true,run]
    split
    · rfl
    · simp
  simp [record,ok,m]

theorem given_iff (u : run b q=some z) :
    z.gift=.given ↔ ∃ w, q.reason=.gift w ∧ Bound q.f w ∧ Gift q.f w.will ∧
      covered q.f=0 ∧ q.f.own=none ∧ Coherent q.f ∧ Executed q.f ∧ Size q.f := by
  obtain ⟨_,_,_,_,_,s⟩ := (run_iff ..).mp u
  rw [← s]
  cases e : q.reason <;> simp [stage,e,InnerGift.gift_iff]

theorem intended_iff (u : run b q=some z) : z.gift=.intended ↔ Attempt q := by
  obtain ⟨h,_,_,_,_,s⟩ := (run_iff ..).mp u
  rw [← s]
  constructor
  · intro i
    rcases h.reason with c|o
    · have sup := h.support
      cases e : q.reason with
      | gift w =>
        rw [e,Support] at sup
        have done : InnerGift.fulfills q.f w=true :=
          (Bool.and_eq_true ..).mpr ⟨(binds_iff ..).mpr sup,(clear_iff ..).mpr c⟩
        simp [stage,e,done] at i
      | _ => simp [stage,e] at i
    exact o
  rintro ⟨w,e,o⟩
  simp [stage,e,o.invalid.2.1]

theorem author_iff (u : run b q=some z) (p) :
    z.explanation.detail=some p ↔ Interest q.f ∧ z.quotation.detail=some p := by
  obtain ⟨_,_,_,v,x,_⟩ := (run_iff ..).mp u
  rcases x with ⟨_,a⟩|⟨⟨_,_,o⟩,bad⟩
  · rw [a.2,v.2]
  have n : ¬ Interest q.f := fun i => by
    have g := o.1.2.2.2.2
    rw [i.1] at g
    contradiction
  simp [bad,n]

theorem donation (u : run b q=some z) (g : z.gift=.given) :
    z.quotation.right=.entitled q.receipt.what.units ∧
    z.explanation=⟨.noTransfer,none⟩ ∧
    ((∃ p, z.quotation.detail=some p) ↔ LimitsMet q) := by
  obtain ⟨h,_,_,v,x,_⟩ := (run_iff ..).mp u
  obtain ⟨_,_,d,_,_,_,c,e,s⟩ := (given_iff u).mp g
  have k := ((original _).mp ⟨e,s,c⟩).1
  have n : NoClaim q.f := .inl (by rw [d.2.2.2.2]; simp)
  exact ⟨by rw [v.1,h.observation.receipt,paid q.f e],
    ((assessment h _).mpr x).symm.trans (noSecond _ _ _ k n),exists_iff (projects u)⟩

theorem no_contract (u : run b q=some z) (i : z.gift=.intended) :
    step b q=none ∧ z.explanation=⟨.unreconciled,none⟩ ∧
    (∀ p, z.quotation.detail=some p ↔ LimitsMet q ∧ Statutory q p) := by
  obtain ⟨h,_,_,_,x,_⟩ := (run_iff ..).mp u
  have k := (intended_iff u).mp i
  exact ⟨(k.refused b q.benefit).1,((assessment h _).mpr x).symm.trans
    ((assessment h _).mpr (.inr ⟨k,rfl⟩)),transfer_iff (projects u)⟩

end Dogma.ThirdInKind
