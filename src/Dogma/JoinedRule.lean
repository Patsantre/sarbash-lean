import Dogma.JoinedUnits
set_option autoImplicit false
namespace Dogma.Joined.Events
open Offset


def Ground (f : Events) (q : Text) :=
  match q with
  | .could => f.other.basis.earlier f.sale.arrived=true ∧
              f.other.arises.earlier f.sale.arrived=true
  | .list => f.other.basis.earlier f.sale.arrived=true
  | .words => f.other.basis.through f.sale.arrived=true

def Special (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.other.owner=f.principal.debtor ∧ f.other.obligor=f.principal.lender ∧
  f.other.currency=f.principal.currency ∧ p.noBar=true ∧
  s.what.fromParty=f.principal.debtor ∧ s.what.toParty=f.sale.buyer ∧
  s.what.active=f.other.key ∧ s.what.passive=f.principal.key ∧
  s.deal=f.principal.deal ∧ 0<s.what.amount ∧
  f.sale.date.through s.time=true ∧ s.what.received=some t ∧ s.time.through t=true ∧
  f.other.arises.through t=true ∧ Mature t f.other.term ∧
  Cut.Prior f.other.term f.sale.arrived ∧ f.Ground p.basis

theorem origins (f : Events) (p : Plan) (a : p.noBar=true) :
    Cut.Origin p.basis.atCut (Triangle.proof (f.contest p)) f.sale.arrived ↔ f.Ground p.basis := by
  cases p.basis <;> simp [Cut.Origin,Text.atCut,Ground,Triangle.proof,contest,a]

theorem triangleRule (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (past : f.sale.arrived.through t=true) :
    f.Qualified p s t ↔ f.Special p s t := by
  have prev : f.sale.date.through t=true := by
    have m := h.1.2.2.2.2.2.2.1
    simp only [Moment.through_iff,Moment.before_iff] at m past ⊢
    omega
  have matured : f.principal.due.through t=true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := h.1
    simp only [Moment.through_iff,Moment.before_iff] at m past ⊢
    omega
  constructor
  · intro k
    obtain ⟨a,b,c,d,e,g,i,r,co,o⟩ := f.identity p s t k
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,de⟩,_,⟨_,current,prior,org⟩,
      _,_,_,⟨_,_,_,_,_,_,_,_,_,_,positive⟩,_,_,_,x,recv,ontime,_⟩ := k
    have eq : s.what.received=some x := recv
    cases Option.some.inj (r.symm.trans eq)
    change (f.other.arises.through t && (due t f.other.term || false))=true at current
    simp only [Bool.or_false,Bool.and_eq_true,due_iff] at current
    exact ⟨a,b,co,o,c,d,e,g,i,positive,de,r,ontime,current.1,current.2,prior,(f.origins p o).mp org⟩
  · rintro ⟨a,b,co,o,c,d,e,g,i,positive,de,r,ontime,born,mat,prior,org⟩
    have w := f.parties h
    have arranged : Cut.ordered (Triangle.proof (f.contest p))=true := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,v,_⟩ := h.1
      exact (Cut.ordered_iff _).mpr ⟨u,v⟩
    have admitted : Cut.current (Triangle.proof (f.contest p)) t=true := by
      change (f.other.arises.through t && (due t f.other.term || false))=true
      simp [born,due_iff,mat]
    have barred : (f.opposing p).bars=[] := by simp [opposing,o]
    have matching : s.what.fromParty≠f.principal.lender := by rw [c]; exact w.1
    have unequal : s.what.active ≠ s.what.passive := by rw [e,g];exact Ne.symm w.2.2.2.2.2.2.1
    have self : t.through t=true := by simp [Moment.through]
    refine ⟨⟨a,b,c,d,rfl,rfl,e,g,i,de⟩,r,⟨arranged,admitted,prior,(f.origins p o).mpr org⟩,
      rfl,rfl,(fun _ => rfl),⟨i,c.trans a.symm,rfl,e,g,matching,w.1,unequal,rfl,rfl,positive⟩,
      ⟨b,.inl a⟩,congrArg Object.money co,.inl ⟨_,rfl⟩,
      t,r,ontime,self,born,f.presentBy p t prev,⟨.inr mat,.inr (.inr (.inr ⟨_,rfl,matured⟩)),barred,rfl,?_,.inl ?_⟩⟩
    · rintro ⟨j,eq,_⟩; cases eq
    · rintro ⟨j,eq,_⟩; cases eq

def Rule (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.Special p s t ∨ f.Ordinary p s t

theorem rule (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (past : f.sale.arrived.through t=true) :
    f.Permitted p s t ↔ f.Rule p s t := by
  simp only [Permitted,Rule,f.triangleRule h p s t past]

theorem legalAmount (f : Events) (h : f.Admissible) (p : Plan) (n : Item Statement) (x : Nat) :
    f.amount p n=x ↔ Extent (f.Rule p n f.testAt) f.afterCash f.other.amount n.what.amount x :=
  extent _ _ _ _ _ _ ((f.canPost_iff h p n _ (f.testDate h)).trans (f.rule h p n _ (f.testDate h)))

end Dogma.Joined.Events
