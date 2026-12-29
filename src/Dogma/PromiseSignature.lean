import Dogma.PromiseTriangle



set_option autoImplicit false
namespace Dogma.Personal.Promise.Triangle
open Backing.Schedule (Plan order onTime answer sent)
open Receipts (History View)
abbrev account (p : Plan) := Backing.Schedule.file p

theorem unpaid (p : Plan) (t : Moment) (u : order p t=true)
    (h : volume p.price t p.paid<p.price.units) :
    ∃ v, (account p).defaultAt=some v ∧
      p.contract.concluded.through v=true ∧ v.through t=true := by
  have k := (Backing.Schedule.joined _ _ u).2.2.1
  simp only [order,Bool.and_eq_true,and_assoc] at u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,w,g,_⟩ := u
  have m := cut_monotone p.price p.paid p.last t (by simp only [Moment.before_iff,Moment.through_iff] at g ⊢; omega)
  have l := Nat.lt_of_le_of_lt m h
  simp only [account,Backing.Schedule.file,if_pos l]
  split
  · exact ⟨_,rfl,by simp only [Moment.before_iff,Moment.through_iff,sent] at k d w g ⊢;omega,
      by simp only [Moment.before_iff,Moment.through_iff,sent] at k d w g ⊢;omega⟩
  · exact ⟨_,rfl,by simp only [Moment.before_iff,Moment.through_iff,sent] at k d w g ⊢;omega,
      by simp only [Moment.before_iff,Moment.through_iff,sent] at k d w g ⊢;omega⟩

theorem complete (o p t) : (∃ b z, review o p t=some (b,z)) ↔
    signed o p=true ∧ order p t=true ∧ History (account p) p.currency t p.paid := by
  simp only [← Receipts.check,review,answer,Receipts.evaluate,account]
  cases signed o p <;> cases order p t <;>
    cases Receipts.matchesDebt (Backing.Schedule.file p) p.currency t p.paid <;> simp

def OwesUnder (o : Writing) (p : Plan) (t : Moment) (r : Suit) :=
  let n := volume p.price t p.paid
  let u := p.price.units-n
  n<p.price.units ∧
    r=⟨p.price.creditor,(basis o).third,(basis o).deed,p.price.key,.money p.currency,
      min u ((basis o).limit.getD u)⟩

theorem exactAmount (o p t b z) (h : review o p t=some (b,z)) (r : Suit) :
    z.request=some r ↔ OwesUnder o p t r := by
  constructor
  · intro k
    obtain ⟨_,a,w,_,_,x,y,u,n,i,j,_,l⟩ := own _ _ _ _ _ _ h k
    obtain ⟨_,c,e,_⟩ := agreement _ _ _ _ _ h
    rw [← received_iff] at i
    dsimp [OwesUnder]
    rw [i]
    exact ⟨j,by cases r; simp_all only [Suit.mk.injEq]⟩
  rintro ⟨lower,rfl⟩
  unfold review at h
  split at h <;> try contradiction
  rename_i g
  obtain ⟨l,u,_⟩ := (Backing.Schedule.result ..).mp h
  have z0 := unpaid p t l lower
  have q := (Receipts.evaluate_iff ..).mp u
  obtain ⟨k,v,_,y,_⟩ := q.1
  simp only [signed,matchesPrice,distinct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at g
  obtain ⟨j,_,_,_,_,_,_,_,a,d,m,_,e,_,_,_,r⟩ := g
  have f : (date o).through t=true := by
    change p.contract.concluded.through t=true at y
    simp only [Moment.through_iff] at e y ⊢;omega
  have w : (date o).day≤t.day := by rw [Moment.through_iff] at f;omega
  apply (Receipts.stillDue _ _ _ _ _ _ _ u).mpr
  refine ⟨volume p.price t p.paid,(received_iff ..).mp rfl,?_,lower,?_,?_⟩
  · refine ⟨?_,?_,f,z0,w,rfl,rfl,rfl,fun _ => ⟨k,v,Nat.sub_le ..⟩,?_,?_,Or.inl ?_⟩
    · simp [Founded,clause,instrument,Defined,contract,j,a,d,m]
    · simp [clause,instrument,included,agreed,related,refers,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
  · change 0<min (p.price.units-volume p.price t p.paid)
      (((basis o).limit.map (·-0)).getD (p.price.units-volume p.price t p.paid))
    cases v0 : (basis o).limit <;> simp [v0] at r ⊢ <;> omega
  · simp [clause,instrument,amount,prepare,account,Backing.Schedule.file,j]
end Dogma.Personal.Promise.Triangle
