import Dogma.OffsetExchange
import Dogma.OffsetBanCourse
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Offset.Register.Exchange.Same
open Audit
def ban (r : Registry) (i : Key) :=
  {r with acts:=fun k => if k=i then (r.acts k).map (fun (f : Hearing.File) => {f with prohibited:=true}) else r.acts k}

theorem unchanged (r i) :
    (ban r i).rights=r.rights ∧ (ban r i).born=r.born ∧ (ban r i).copies=r.copies ∧
    (∀ j,j≠i → (ban r i).acts j=r.acts j) ∧
    (∀ f,r.acts i=some f → (ban r i).acts i=some {f with prohibited:=true}) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro j ne; simp [ban,ne]
  · intro f h; simp [ban,h]

theorem refused (p s e c who f i a b n)
    (ok : Mandate.Founded p s e c who f i a b n) :
    f.prohibited=false ∧
    Basis p s e c {f with prohibited:=true} .ineligible ∧
    decideAct p s e c who {f with prohibited:=true}=some (.stop i) := by
  obtain ⟨_,known,t⟩ := Mandate.authority _ _ _ _ _ _ _ _ _ _ ok
  have pos : 0<c.text.amount := t.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have closed : Basis p s e c {f with prohibited:=true} .ineligible := by
    refine ⟨?_,Nat.ne_of_gt pos⟩
    have clear : (stamped {f with prohibited:=true} c e).availableRight=f.availableRight := rfl
    unfold Hearing.verdict
    rw [clear]
    cases k : f.availableRight <;> first | rfl | simp [k,Evidence.allows] at known
  exact ⟨t.2.1,closed,(whyStop ..).mpr ⟨ok.2.1,ok.1,.ineligible,closed⟩⟩

theorem switched (r p s e i a b n) (posted : step r p s e=some (.net i a b n)) :
    step (ban r i) p s e=some (.stop i) ∧
    ∃ k who c f, e.what=.delivery k who ∧ r.copies k=some c ∧ c.act=i ∧
      r.acts i=some f ∧ c.text=f.d.notice.what ∧ f.prohibited=false ∧
      Basis p s e c {f with prohibited:=true} .ineligible := by
  obtain ⟨run,check⟩ := (step_iff ..).mp posted
  cases h : e.what with
  | payment =>
    simp only [inspect,h,cash_iff] at run
    obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := run
    contradiction
  | delivery k who =>
    simp only [inspect,h,delivered_iff] at run
    obtain ⟨c,f,cp,act,ra,rb,d⟩ := run
    have ok := (Mandate.net_iff ..).mp d
    obtain ⟨good,why,stop⟩ := refused _ _ _ _ _ _ _ _ _ _ ok
    have eq := ok.2.1
    subst i
    refine ⟨(step_iff ..).mpr ⟨?_,?_⟩,k,who,c,f,rfl,cp,rfl,act,ok.1.2.1,good,why⟩
    · simp only [inspect,h,delivered_iff]
      exact ⟨c,{f with prohibited:=true},cp,(unchanged ..).2.2.2.2 f act,ra,rb,stop⟩
    · simp only [safe,Bool.and_eq_true] at check
      exact check.1.1.1

def paired (x y : Item Delivery) :=
  x.what.forKey != y.what.forKey && x.what.units==y.what.units &&
  x.what.giver==y.what.recipient && x.what.recipient==y.what.giver &&
  x.what.giver != x.what.recipient && x.what.object==y.what.object &&
  Foreign.money x.what.object
def Crossed (x y : Item Delivery) :=
  x.what.forKey≠y.what.forKey ∧ x.what.units=y.what.units ∧
    x.what.giver=y.what.recipient ∧ x.what.recipient=y.what.giver ∧
    x.what.giver≠x.what.recipient ∧ ∃ k,x.what.object=.money k ∧ y.what.object=.money k

theorem paired_iff (x y) : paired x y=true ↔ Crossed x y := by
  simp [paired,Crossed,Foreign.money_iff,and_assoc]
  intro _ _ _ _ _
  exact ⟨fun ⟨h,k,m⟩ => ⟨k,m,h.symm.trans m⟩,fun ⟨k,m,n⟩ => ⟨m.trans n.symm,k,m⟩⟩
end Dogma.Offset.Register.Exchange.Same
