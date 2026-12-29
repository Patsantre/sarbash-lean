import Dogma.PleaDelivery


set_option autoImplicit false
namespace Dogma.Personal.Plea.Bargain
open Dogma.Sale

theorem contents (x) (h : context x=true) :
    x.seller=(x.record.terms.seller,signed x) ∧ x.buyer=(x.record.terms.buyer,signed x) ∧
    InScope (skeleton x) ∧ (x.quantity=1 ∨ x.quantity=x.record.terms.price) ∧
    delivered x≤x.quantity := by
  simp only [context,attached,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    admission,and_assoc] at h
  obtain ⟨s,_,_,_,_,a,b,d,e,_⟩ := h
  exact ⟨a,b,s,d,e⟩

theorem unaltered (x y) (h : context x=true) (k : context y=true)
    (same : x.seller=y.seller ∨ x.buyer=y.buyer) :
    x.record.terms=y.record.terms ∧ x.quantity=y.quantity ∧ x.supplyDay=y.supplyDay ∧
      x.dueDay=y.dueDay ∧ x.exempt=y.exempt ∧ goods x=goods y ∧ money x=money y := by
  obtain ⟨a,b,_⟩ := contents _ h
  obtain ⟨i,j,_⟩ := contents _ k
  rw [a,b,i,j] at same
  have u : signed x=signed y := same.elim (congrArg Prod.snd) (congrArg Prod.snd)
  simp only [signed,Text.mk.injEq] at u
  obtain ⟨_,p,q,r,s,t⟩ := u
  exact ⟨p,q,r,s,t,by simp [goods,p,q],by simp [money,p]⟩

def single (x : History) :=
  if context x && x.quantity==1 then Dogma.Sale.run (skeleton x) else none

theorem single_iff (x r) : single x=some r ↔
    context x=true ∧ x.quantity=1 ∧ Result (skeleton x) r := by
  cases c : context x <;> by_cases e : x.quantity=1 <;> simp [single,sale_iff,c,e]

theorem consistent (x r) (h : single x=some r) :
    goods x=transfer (skeleton x).terms ∧ money x=fee (skeleton x).terms ∧
    r.article.openAmount=1-delivered x ∧
    protection x=(if x.exempt || r.article.openAmount==0 then 0 else x.record.terms.price) := by
  obtain ⟨inForce,one,a⟩ := (single_iff ..).mp h
  have sold := (sale_iff ..).mpr a
  have valid := (admission ..).mpr (contents _ inForce).2.2.1
  rw [run,if_pos valid] at sold
  cases sold
  have same : goods x=transfer (skeleton x).terms := by simp [goods,skeleton,one,transfer]
  have eq : (balance (transfer (skeleton x).terms) (skeleton x).atTime
      (skeleton x).events).openAmount=1-delivered x := by
    unfold delivered
    rw [same];rfl
  refine ⟨same,rfl,eq,?_⟩
  rw [reduced _ inForce,eq]
  cases x.exempt <;> by_cases d : delivered x=0 <;> simp [earned,d,one] <;> split <;> omega
end Dogma.Personal.Plea.Bargain
