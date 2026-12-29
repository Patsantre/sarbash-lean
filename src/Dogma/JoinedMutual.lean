import Dogma.JoinedSetoff
set_option autoImplicit false

namespace Dogma.Joined.Events
open Offset



def bilateral (f : Events) (p : Plan) (s : Item Statement) : Hearing.File :=
  {d:=⟨Triangle.material (f.contest p) f.residual,f.opposing p,s,none⟩,
   bornActive:=f.other.arises,bornPassive:=Triangle.knownBy (f.contest p).price}

def Ordinary (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.other.owner=f.principal.debtor ∧ f.other.obligor=f.sale.buyer ∧
  f.other.currency=f.principal.currency ∧ p.noBar=true ∧
  s.what.fromParty=f.principal.debtor ∧ s.what.toParty=f.sale.buyer ∧
  s.what.active=f.other.key ∧ s.what.passive=f.principal.key ∧
  s.deal=f.principal.deal ∧ 0<s.what.amount ∧
  f.sale.date.through s.time=true ∧ s.what.received=some t ∧ s.time.through t=true ∧
  f.other.arises.through t=true ∧ Mature t f.other.term

def direct (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.sale.date.through s.time && s.what.received == some t &&
    Hearing.verdict {} (f.bilateral p s) t == .yes

theorem ordinary_iff (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (past : f.sale.arrived.through t=true) :
    f.direct p s t=true ↔ f.Ordinary p s t := by
  have prev : f.sale.date.through t=true := by
    have m := h.1.2.2.2.2.2.2.1
    simp only [Moment.through_iff,Moment.before_iff] at m past ⊢
    omega
  have matured : f.principal.due.through t=true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := h.1
    simp only [Moment.through_iff,Moment.before_iff] at m past ⊢
    omega
  have eq : (f.bilateral p s).availableRight=.yes := rfl
  simp only [direct,Bool.and_eq_true,beq_iff_eq,testimony _ _ eq]
  constructor
  · rintro ⟨⟨de,r⟩,_,_,_,⟨i,u,d,e,g,_,_,_,_,_,positive⟩,⟨b,side⟩,co,_,x,y,ontime,_,born,_,mat,_,barred,_⟩
    have a : f.other.owner=f.principal.debtor := by
      rcases side with a|⟨q,z,_⟩
      · exact a
      · cases z
    have cu : Object.money f.other.currency=Object.money f.principal.currency := co
    have bar : (if p.noBar then ([] : List Stop) else [.agreement])=[] := barred
    have o : p.noBar=true := by cases q : p.noBar <;> simp_all
    have r' : s.what.received=some x := y
    cases Option.some.inj (r.symm.trans r')
    have mat' : Mature t f.other.term := by
      rcases mat with q|q
      · cases q
      · exact q
    exact ⟨a,b,Object.money.inj cu,o,u.trans a,d,e,g,i,positive,de,r,ontime,born,mat'⟩
  · rintro ⟨a,b,co,o,c,d,e,g,i,positive,de,r,ontime,born,mat⟩
    have w := f.parties h
    have barred : (f.opposing p).bars=[] := by simp [opposing,o]
    have matching : s.what.fromParty≠s.what.toParty := by rw [c,d];exact w.2.1
    have unequal : s.what.active≠s.what.passive := by rw [e,g];exact Ne.symm w.2.2.2.2.2.2.1
    have self : t.through t=true := by simp [Moment.through]
    refine ⟨⟨de,r⟩,rfl,rfl,(fun _ => rfl),⟨i,c.trans a.symm,d,e,g,matching,?_,unequal,rfl,rfl,positive⟩,
      ⟨b,.inl a⟩,congrArg Object.money co,.inl ⟨_,rfl⟩,
      t,r,ontime,self,born,f.presentBy p t prev,⟨.inr mat,.inr (.inr (.inr ⟨_,rfl,matured⟩)),barred,rfl,?_,.inl ?_⟩⟩
    · change f.principal.debtor≠s.what.toParty
      rw [d]; exact w.2.1
    · rintro ⟨j,z,_⟩; cases z
    · rintro ⟨j,z,_⟩; cases z

def canPost (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.passes p s t || f.direct p s t

def Permitted (f : Events) (p : Plan) (s : Item Statement) (t : Moment) :=
  f.Qualified p s t ∨ f.Ordinary p s t

theorem canPost_iff (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (past : f.sale.arrived.through t=true) :
    f.canPost p s t=true ↔ f.Permitted p s t := by
  simp only [canPost,Bool.or_eq_true,f.passes_iff h p s t past,f.ordinary_iff h p s t past,Permitted]

theorem exclusive (f : Events) (h : f.Admissible) (p : Plan) (s : Item Statement) (t : Moment)
    (a : f.Qualified p s t) (b : f.Ordinary p s t) : False :=
  (f.parties h).2.2.2.1 (((f.identity p s t a).2.1).symm.trans b.2.1)

end Dogma.Joined.Events
