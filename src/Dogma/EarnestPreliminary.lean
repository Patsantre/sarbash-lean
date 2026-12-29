import Dogma.EarnestBargain
import Dogma.ForfeitWriting


set_option autoImplicit false
namespace Dogma.Earnest.Preliminary
open Dogma.Forfeit.Writing (Offer Valid)
inductive Role where | buyer | seller deriving DecidableEq
inductive Action where
  | conclude (future : Bargain.Terms)
  | give (obj : Object) (units : Nat)
  deriving DecidableEq
structure Plan where
  id : Key
  sale : Bargain.Terms
  left : Key
  right : Key
  promised : List (Role × Action)
  last : Moment
  deriving DecidableEq
structure Sign where
  person : Person
  text : Plan
  empowered : Bool
  signed : Moment
structure File where
  plan : Plan
  marks : List Sign
  start : Moment
  proof : Dogma.Evidence

def target (p : Plan) (s : Role) := (s,Action.conclude p.sale)
def subject (p : Plan) :=
  let v := target p .buyer
  let w := target p .seller
  decide (p.promised=[v,w] ∨ p.promised=[w,v])

def signed (x : File) (u : Person) :=
  x.marks.any fun a => a.person==u && a.text==x.plan && a.empowered && a.signed.through x.start
def sensible (p : Plan) :=
  p.id != p.sale.id && p.left != p.right && p.sale.buyer != p.sale.seller &&
  decide (0<p.sale.quantity ∧ 0<p.sale.price)

def agreed (x : File) (t : Moment) :=
  x.proof==.yes && sensible x.plan && subject x.plan &&
  x.start.earlier x.plan.last && x.start.through t &&
  signed x x.plan.sale.buyer && signed x x.plan.sale.seller
def Signed (x : File) (u : Person) :=
  ∃ a ∈ x.marks, a.person=u ∧ a.text=x.plan ∧ a.empowered=true ∧ a.signed.through x.start=true

theorem agreement (x t) : agreed x t=true ↔
    x.proof=.yes ∧ sensible x.plan=true ∧ subject x.plan=true ∧
    x.start.earlier x.plan.last=true ∧ x.start.through t=true ∧
    Signed x x.plan.sale.buyer ∧ Signed x x.plan.sale.seller := by
  simp [agreed,signed,Signed,List.any_eq_true,and_assoc]

def debt (p : Plan) (s : Role) : Bond :=
  let (i,a,b) := if s=.buyer then (p.left,p.sale.buyer,p.sale.seller)
    else (p.right,p.sale.seller,p.sale.buyer)
  ⟨i,p.id,p.sale.id,.agreement,a,b,.doAct,.other p.sale.id,1⟩
def main (x : File) (t : Moment) :=
  if agreed x t then some (debt x.plan .buyer,debt x.plan .seller) else none

theorem promises (x t b c) : main x t=some (b,c) ↔
    agreed x t=true ∧ b=debt x.plan .buyer ∧ c=debt x.plan .seller := by
  simp [main,eq_comm (a:=b),eq_comm (a:=c)]

theorem contents {x t b c} (h : main x t=some (b,c)) (s : Role) (a : Action) :
    (s,a) ∈ x.plan.promised ↔ a=.conclude x.plan.sale := by
  have u := ((agreement ..).mp ((promises ..).mp h).1).2.2.1
  simp only [subject,decide_eq_true_eq] at u
  rcases u with m|m <;> cases s <;> simp [m,target]

theorem noTransfer {x t b c} (h : main x t=some (b,c)) (s : Role) (a n) :
    (s,Action.give a n) ∉ x.plan.promised := by
  simp [contents h]

theorem mirrored {x t b c} (h : main x t=some (b,c)) :
    b.debtor=x.plan.sale.buyer ∧ c.debtor=x.plan.sale.seller ∧ b.creditor=c.debtor ∧
    c.creditor=b.debtor ∧ b.key≠c.key ∧ b.object=.other x.plan.sale.id ∧
    c.object=b.object ∧ b.conduct=.doAct ∧ c.conduct=.doAct := by
  obtain ⟨u,rfl,rfl⟩ := (promises ..).mp h
  have k := ((agreement ..).mp u).2.1
  simp only [sensible,Bool.and_eq_true,bne_iff_ne] at k
  simp [debt,k.1.1.2]

def penalty (x : File) (t : Moment) (s : Role) (a : Offer) (p : Dogma.Evidence) :=
  if agreed x t && Forfeit.Writing.samePaper a then
    some (Forfeit.Writing.rule .author a (debt x.plan s) .missing p)
  else none
theorem penalty_iff (x t s a p) : penalty x t s a p=some .effective ↔
    agreed x t=true ∧ Forfeit.Writing.samePaper a=true ∧ Valid a (debt x.plan s) .missing ∧
      p=.yes := by
  simp [penalty,Forfeit.Writing.effective,and_assoc]
theorem carried {x t s a p} (h : penalty x t s a p=some .effective) :
    let b := debt x.plan s
    (Forfeit.Writing.clause a b .missing).instrument.recognizes b.key .contract=true ∧
      preliminary .ordinary .penalty (Forfeit.Writing.agreed a b .missing) none=.applies := by
  obtain ⟨_,_,v,_⟩ := (penalty_iff ..).mp h
  exact ⟨(Forfeit.Writing.transfer ..).mpr v,by simp [preliminary,Forfeit.Writing.agreed_iff,v.1]⟩
end Dogma.Earnest.Preliminary
