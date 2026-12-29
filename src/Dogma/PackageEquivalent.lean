import Dogma.PackageBalance
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio



theorem shared (i : Input) (s : Input.State) (c : Contract) (z : Totals)
    (h : i.read=some s) (m : i.Measured) (goods : (details c).lot=i.lot)
    (cash : c.cash=i.price) (rule : c.conversion=i.terms.back)
    (a : read c i.history i.now=some z) :
    z=s.sums ∧ i.valuation s=some (sums c z) := by
  obtain ⟨_,u,v,_⟩ := (Input.read_iff ..).mp h
  obtain ⟨_,_,_,_,k,r,_⟩ := (read_iff ..).mp a
  change Received c.cash _ _ _ at r
  rw [goods] at k
  rw [cash] at r
  simp only [←received_iff] at u v k r
  have eq : z=s.sums := by
    have l := k.symm.trans v
    have e := r.symm.trans u
    cases z;cases s with
    | mk b d => cases b;simp_all
  have swap : i.terms.back.back=i.terms := by cases i.terms <;> rfl
  change c.supply.debt=i.lot at goods
  refine ⟨eq,?_⟩
  simp only [Input.valuation,(Input.measured_iff _).mpr m,if_true,sums,bought,dueFor,
    countBy,scale,size,price,rule,swap,goods,cash,eq,Input.p,Input.q]

theorem equalLots {c xs t z} (a : Journal c xs t z)
    (lin : c.conversion=.uniform) (n : Nat) :
    ((sums c z).acceptedPrice.exact 1=some n ↔ n*size c=z.taken*price c) ∧
    ((sums c z).unpaidAccepted.exact 1=some n ↔
      n*size c=z.taken*price c-z.paid*size c) ∧
    ((sums c z).missingPrice.exact 1=some n ↔
      n*size c=min ((size c-z.taken)*price c) ((price c-z.paid)*size c)) := by
  obtain ⟨_,l,m,r⟩ := (value_iff a _).mp rfl
  have p := (allocated a).1
  simp only [l,m,r,Scale.exact_iff,Nat.one_mul,scale,unearned,balance,dueFor,
    lin,den,weight,p,true_and,Nat.mul_sub_right_distrib]
  rw [Nat.mul_comm (price c) (size c)]

theorem oldAmount (o : Order) (n : Nat) (h : Priced o) :
    dueFor (stated o) n=n*o.unitPrice*scale (stated o) := by
  change n*o.cash.units=n*o.unitPrice*o.lot.units
  rw [h.2.2.2.2.2,Nat.mul_comm o.lot.units o.unitPrice,Nat.mul_assoc]

theorem oldMissing (o : Order) (xs t z) (a : totals o xs t=some z) :
    unearned (stated o) z=deficiency o z*scale (stated o) := by
  have eq := (parts _ _ _ _ a).1
  have k := ((totals_iff ..).mp a).1.1
  unfold unearned
  rw [oldAmount o z.taken k]
  change o.cash.units*scale (stated o)-acceptedValue o z*scale (stated o)=_
  rw [←eq,Nat.add_mul,Nat.add_sub_cancel_left]

theorem toUnits (o : Order) (xs t z) (a : totals o xs t=some z) :
    (sums (stated o) z).acceptedPrice.exact 1=some (acceptedValue o z) ∧
    (sums (stated o) z).unpaidAccepted.exact 1=some (acceptedValue o z-z.paid) ∧
    (sums (stated o) z).missingPrice.exact 1=some (Equivalent.capNow o z) := by
  have h := ((totals_iff ..).mp a).1.1
  have g := (read_iff ..).mp ((oldRead o xs t).trans a)
  obtain ⟨_,l,m,r⟩ := (value_iff g _).mp rfl
  have p := (denominators g).1
  simp only [l,m,r,oldMissing _ _ _ _ a,Scale.exact_iff,p,true_and,Nat.one_mul,
    oldAmount o _ h,acceptedValue,Nat.mul_sub_right_distrib]
  change min (openPrice o z) (deficiency o z)*scale (stated o)=
    min _ (openPrice o z*scale (stated o))
  rcases Nat.le_total (openPrice o z) (deficiency o z) with x|x
  · rw [Nat.min_eq_left x,Nat.min_eq_right (Nat.mul_le_mul_right _ x)]
  · rw [Nat.min_eq_right x,Nat.min_eq_left (Nat.mul_le_mul_right _ x)]

end Dogma.Exchange.Batch.Package
