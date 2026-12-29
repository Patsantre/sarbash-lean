import Dogma.SeparateCash
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)

open DerivedReturn (received linked amount)
variable {a : Model.Answer} {p : Model.Rules} {b d : Accounts} {es : List Life.Event}

theorem bounded (h : PostedAll a p b es d) (s : ∀ j, (b j).paid ≤ capacity a j) :
    ∀ j, (d j).paid ≤ capacity a j := by
  induction h with
  | nil => exact s
  | cons e _ ih =>
    obtain ⟨_,_,g⟩ := e
    exact ih (step_safe s g).limit




theorem postings (h : PostedAll a p b es d) (j : EventId) (q : Path) :
    (b j).paid + received (es.filter (linked p j q)) ≤ (d j).paid ∧
    ((d j).chosen = some q → (b j).paid + received (es.filter (linked p j q)) = (d j).paid) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | @cons b mid d e es step tail ih =>
    obtain ⟨r,t,paid⟩ := step
    obtain ⟨m,x,y,w,n,_,_,_,_,_,_,mark,fact,_,_,_,_,_,_,_,_,rfl⟩ := t
    obtain ⟨_,add,other⟩ := DerivedReturn.transfer paid
    obtain ⟨le,eq⟩ := ih
    by_cases src : m.source = j
    · subst j
      have lock := retainAll tail m.source m.path (by rw [add])
      rw [add] at le eq
      by_cases way : m.path = q
      · subst q
        simp only [List.filter_cons,linked,mark,eq_self,true_and,decide_True,↓reduceIte,
          received,amount,fact,← Nat.add_assoc]
        exact ⟨le,eq⟩
      · have diff : (d m.source).chosen ≠ some q := by simp [lock,way]
        have small := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (b m.source).paid n) _) le
        simpa [List.filter_cons,linked,mark,way,diff] using small
    · rw [other j (Ne.symm src)] at le eq
      simpa [List.filter_cons,linked,mark,src] using And.intro le eq

def cash (i : Integrated.Request) (j : EventId) (q : Path) :=
  received ((returns i.input).filter (linked i.input.story.rules j q))

theorem accountBound {v i k z} (o : Observed v i k z) (j : EventId) (q : Path) :
    (z.answer.accounts j).paid ≤ capacity z.answer.principal j ∧
    cash i j q ≤ (z.answer.accounts j).paid ∧
    ((z.answer.accounts j).chosen = some q → cash i j q = (z.answer.accounts j).paid) := by
  cases k with
  | certified =>
    obtain ⟨g,_⟩ := o
    have settled := (Revision.accepted g.primary).2.2.1
    have bound := settle_safe (b:=fun _ => {}) (fun _ => Nat.zero_le _) settled
    exact ⟨bound.limit j, by simpa [cash] using DerivedReturn.accounted (b:=fun _ => {}) (fun _ => Nat.zero_le _) settled j q⟩
  | conditional id why =>
    obtain ⟨_,_,a,b,_,posts,rfl,_⟩ := o
    exact ⟨bounded posts (fun _ => Nat.zero_le _) j, by simpa [provisional,cash,Integrated.Report.answer] using postings posts j q⟩

def remainder (i : Integrated.Request) (z : Integrated.Report) (j : EventId) :=
  capacity z.answer.principal j - cash i j .refund

theorem identity {v i k z} (o : Observed v i k z) (j : EventId) :
    cash i j .refund + remainder i z j = capacity z.answer.principal j := by
  have x := accountBound o j .refund
  exact Nat.add_sub_of_le (Nat.le_trans x.2.1 x.1)

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
