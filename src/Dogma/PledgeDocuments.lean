import Dogma.PledgeTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Endorsement



inductive Answer where
  | discrepancy
  | amount (used due : Nat)
  deriving Repr, DecidableEq

def check (b : Case) (z : Result) (r : Sale) (a : Option Papers.Act) : Answer :=
  let f := r.interest.fresh
  match a with
  | none => .amount 0 f
  | some d =>
    if d.category=.endorsement ∧ z.terms.security=some d.key ∧ f<d.quantity then .discrepancy
    else
      let paid := Papers.amount z b.payment.i .endorsement b.cut d
      .amount paid (f-paid)

def review (b : Case) (g : Scope) (v : Test) (n : Nat) (a : Option Papers.Act) :=
  match titleOf b with
  | none => []
  | some z => (quotes b g v n).map (fun r => (r,check b z r a))

theorem review_iff (b g v n a r u) :
    (r,u) ∈ review b g v n a ↔
    ∃ z, titleOf b=some z ∧ clause b .security=some true ∧ other b g=true ∧
      Covered z g r.interest ∧ Feasible v z n r ∧ check b z r a=u := by
  cases e : titleOf b with
  | none => simp [review,e]
  | some z =>
    simp only [review,e,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨r,h,rfl,rfl⟩
      obtain ⟨y,t,j,k,p,s⟩ := (quoted ..).mp h
      rw [e] at t
      cases t
      exact ⟨z,rfl,j,k,p,s,rfl⟩
    · rintro ⟨y,t,j,k,p,s,rfl⟩
      cases t
      exact ⟨r,(quoted ..).mpr ⟨z,e,j,k,p,s⟩,rfl,rfl⟩

theorem unchanged (b g v n a) :
    (review b g v n a).map Prod.fst=quotes b g v n := by
  cases e : titleOf b with
  | none => simp [review,quotes,e]
  | some z =>
    simp only [review,e,List.map_map]
    change List.map id (quotes b g v n)=_
    exact List.map_id _

def Sent (b : Case) (z : Result) (d : Papers.Act) :=
  d.byParty=b.payment.i.creditor ∧ d.toParty=b.payment.i.surety ∧
  d.category=.endorsement ∧ z.terms.security=some d.key ∧
  z.date.earlier d.when=true ∧ d.when.through b.cut=true

theorem accepted (b z r d k l) (pos : 0<k) :
    check b z r (some d)=.amount k l ↔
      Sent b z d ∧ d.quantity=k ∧ k+l=r.interest.fresh := by
  have fact : Papers.amount z b.payment.i .endorsement b.cut d=k ↔
      Sent b z d ∧ d.quantity=k := by
    rw [Papers.action _ _ _ _ _ _ pos]
    simp only [Sent,if_true,and_assoc]
  simp only [check]
  split
  · rename_i h
    exact iff_of_false (by intro e;cases e) (fun h' => by omega)
  · rename_i h
    rw [Answer.amount.injEq]
    constructor
    · rintro ⟨a,m⟩
      rw [a] at m
      obtain ⟨s,big⟩ := fact.mp a
      refine ⟨s,big,?_⟩
      have small : ¬r.interest.fresh<d.quantity := fun t =>
        h ⟨s.2.2.1,s.2.2.2.1,t⟩
      omega
    · rintro ⟨s,sz,q⟩
      rw [fact.mpr ⟨s,sz⟩]
      exact ⟨rfl,by omega⟩

theorem balance (b z r a k l) (ok : check b z r a=.amount k l) :
    k+l=r.interest.fresh := by
  cases a with
  | none => cases ok;omega
  | some d =>
    by_cases pos : 0<k
    · exact ((accepted _ _ _ _ _ _ pos).mp ok).2.2
    · simp only [check] at ok
      split at ok
      · cases ok
      · cases ok;omega

theorem detail (b g v n a r k l) (ok : (r,Answer.amount k l) ∈ review b g v n a) :
    k+l=r.interest.fresh ∧ r.toNew≤k+l ∧ k+l≤b.payment.paid.attributed ∧
    r.interest.old+k+l=g.maximum := by
  obtain ⟨z,t,_,_,c,e,s⟩ := (review_iff ..).mp ok
  have p := (title ..).mpr ((Papers.convey_iff ..).mp t).2.2
  have j := (extent _ _ _ p).2.2.2.2.2.2.1
  have u := balance _ _ _ _ _ _ s
  obtain ⟨_,_,_,hi,total,_⟩ := c
  have q := e.2.1
  omega
end Dogma.Personal.Transfer.Collateral.Endorsement
