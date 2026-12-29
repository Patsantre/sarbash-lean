import Dogma.CessionSole


set_option autoImplicit false
namespace Dogma.Cession.Silent
open Bundle Sole

def assign (q : Reference) (complete allowed : Bool) (rs : List Right) (v : Reading)
    (xs : List Satellite) :=
  (unique q rs).bind fun r =>
    if q.amount.isNone && r.b.basis == .agreement && Foreign.cashBond r.b then
      checked complete r (transfer q r) q.atDate allowed v xs
    else none

def RuleOf (q : Reference) (complete allowed : Bool) (rs : List Right) (v : Reading)
    (xs : List Satellite) (b : Right) (ys : List Satellite) :=
  ∃ r, listFor q rs=[r] ∧ q.amount=none ∧ r.b.basis=.agreement ∧
   (r.b.conduct=.doAct ∧ ∃ i, r.b.object=.money i) ∧ complete=true ∧
   linkedRight r (xs.filter (present (transfer q r).move))=r ∧
   ∃ s, Change r (transfer q r) q.atDate allowed s ∧ s.prior.b.units=0 ∧
    Many.Distinct (r.b.key :: xs.map (·.term.key)) ∧
      linkedRight s.acquired (attached v (transfer q r).move xs)=b ∧
      attached v (transfer q r).move xs=ys

theorem assign_iff (q c p rs v xs b ys) :
    assign q c p rs v xs=some (b,ys) ↔ RuleOf q c p rs v xs b ys := by
  simp only [assign,Option.bind_eq_some,unique_iff,RuleOf]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  rw [←Foreign.cashBond_iff]
  have h : q.amount.isNone=true ↔ q.amount=none := by cases q.amount <;> simp
  simp only [Bool.and_eq_true,beq_iff_eq,h]
  split
  · simp_all only [checked_iff,whole_iff,true_and]
  · next no =>
      apply iff_of_false (by intro z;cases z)
      rintro ⟨a,d,b,_⟩
      exact no ⟨⟨a,d⟩,b⟩

theorem principal (q c p rs v xs b ys)
    (ok : assign q c p rs v xs=some (b,ys)) :
    ∃ r, listFor q rs=[r] ∧ b.b={r.b with creditor:=q.buyer} ∧ b.terms.due=r.terms.due ∧
      ∀ y, y ∈ ys ↔ ∃ a ∈ xs, Attached (transfer q r).move a ∧
        Default v a.term ∧ {a with holder:=q.buyer}=y := by
  obtain ⟨r,one,silent,_,_,_,_,s,d,_,_,rfl,rfl⟩ := (assign_iff ..).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,acq,_⟩ := d
  refine ⟨r,one,?_,?_,fun y => follows ..⟩
  · rw [acq]
    simp [linkedRight,transfer,count,silent]
  · rw [acq];rfl
end Dogma.Cession.Silent
