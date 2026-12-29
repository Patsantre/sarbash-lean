import Dogma.GuaranteePairedTitle
import Dogma.Performance


set_option autoImplicit false
namespace Dogma.Guarantee.Match.Title.Spec
structure Record where
  secured : Cession.Right
  prior : List (Item Dogma.Delivery)
  known : Evidence
def credited (q : Record) (x : Deal) := volume q.secured.b x.source.date q.prior
def expected (q : Record) (x : Deal) :=
  {q.secured with b:={q.secured.b with units:=q.secured.b.units-credited q x}}
def fits (q : Record) (x : Deal) (f : Call.Request) (e : Item Ledger.Payment) :=
  q.known==Evidence.yes && Trace.ordered q.prior &&
    q.prior.all (fun y => y.time.earlier x.source.date &&
      y.uid != x.source.id && y.uid != x.side.change.id && y.uid != f.main.demand && y.uid != e.uid) &&
    x.primary==expected q x && x.pact.quantity==x.primary.b.units

def verified (q : Record) (x : Deal) (r : Review.Inquiry) (f : Call.Request)
    (e : Item Ledger.Payment) (t : Moment) :=
  if fits q x f e then run x r f e t else none

theorem exactEntry (q x r f e t s z) : verified q x r f e t=some (s,z) ↔
    q.known=.yes ∧ Trace.Admissible q.prior ∧
    (∀ y ∈ q.prior, y.time.earlier x.source.date=true ∧ y.uid≠x.source.id ∧
      y.uid≠x.side.change.id ∧ y.uid≠f.main.demand ∧ y.uid≠e.uid) ∧
    x.primary=expected q x ∧ x.pact.quantity=x.primary.b.units ∧ run x r f e t=some (s,z) := by
  have h : verified q x r f e t=some (s,z) ↔ fits q x f e=true ∧ run x r f e t=some (s,z) := by
    unfold verified
    split <;> simp_all
  simp [h,fits,Trace.ordered_iff,List.all_eq_true,and_assoc]
theorem preserve (q x r f e t s p z) (h : verified q x r f e t=some (s,p,z)) :
    s.acquired.b.object=q.secured.b.object ∧
    s.acquired.b.units=x.pact.quantity ∧ s.acquired.b.units+credited q x=q.secured.b.units ∧
    s.acquired.b.creditor=p ∧ e.what.beneficiary=p := by
  obtain ⟨_,_,_,i,j,u⟩ := (exactEntry ..).mp h
  obtain ⟨v,a,_,_,_,_,_,_,w,_⟩ := sameHolder _ _ _ _ _ _ _ _ u
  obtain ⟨l,_,_⟩ := (result ..).mp u
  obtain ⟨_,_,_,_,_,_,_,pos,_,_,_,_,sp⟩ := (title_iff ..).mp l
  have ob : s.acquired.b.object=x.primary.b.object := by
    rw [←(Cession.split_iff ..).mpr sp]
    rfl
  have g : x.primary.b.units=q.secured.b.units-credited q x := by rw [i]; rfl
  exact ⟨ob.trans (by rw [i]; rfl),a.trans j.symm,by omega,v,w⟩
end Dogma.Guarantee.Match.Title.Spec
