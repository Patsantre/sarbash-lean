import Dogma.PledgeSharp
import Dogma.EstateDuty
import Dogma.SuretyRefusal
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage



structure Offer where
  request : Refusal.Request
  denials : List Refusal.Denial

def bar (b : Case) (o : Option Offer) :=
  match o with
  | none => false
  | some a =>
    a.request.offered.uid==b.payment.paid.delivery.uid ||
    Refusal.stops b.payment.primary.b b.payment.i.surety a.request b.payment.move.date a.denials

inductive Timing where
  | allRefusals
  | atRefusal
  | bothActs
  deriving Repr, DecidableEq

def liveAt (b : Case) (start t : Moment) :=
  start.through t && decide (b.payment.i.effectiveFrom≤t.day) && b.payment.i.activeOn t.day

def duringTerm (v : Timing) (b : Case) (start : Moment) (o : Offer) :=
  let when_ := liveAt b start
  let p := o.request.offered
  {o with denials:=o.denials.filter fun d =>
    match v with
    | .allRefusals => true
    | .atRefusal =>
      when_ d.when_ && (p.what.giver==b.payment.primary.b.debtor || when_ p.time)
    | .bothActs => when_ d.when_ && when_ p.time}

def prevents (b : Case) (start : Moment) (o : Option Offer) :=
  bar b (o.map (duringTerm .atRefusal b start))

theorem stops_iff (b start o) :
    prevents b start (some o)=true ↔
    o.request.offered.uid=b.payment.paid.delivery.uid ∨
      Refusal.good b.payment.primary.b b.payment.i.surety o.request=true ∧
      ∃ d ∈ o.denials, liveAt b start d.when_=true ∧
        (o.request.offered.what.giver=b.payment.primary.b.debtor ∨
          liveAt b start o.request.offered.time=true) ∧
        d.proposal=o.request.offered.uid ∧ d.byWhom=b.payment.primary.b.creditor ∧
        o.request.offered.time.earlier d.when_=true ∧ d.when_.through b.payment.move.date=true := by
  simp only [prevents,bar,Option.map,duringTerm,Bool.or_eq_true,beq_iff_eq,Refusal.stops,
    Bool.and_eq_true,List.any_eq_true,List.mem_filter,and_assoc]



def admission (begins : Moment) (b : Case) (d : Inheritance.FileData) (o : Option Offer) :=
  !prevents b begins o && b.payment.primary.terms.due.through b.payment.move.date &&
  match Inheritance.own b d b.payment.move.date with
  | none => false
  | some u => u.qty==b.payment.paid.attributed

theorem ordinary (begins b d o) :
    admission begins b d o=true ↔ prevents b begins o=false ∧
      b.payment.primary.terms.due.through b.payment.move.date=true ∧
      Inheritance.Conditions b d b.payment.move.date ∧
      0<Inheritance.cap b ∧ Inheritance.cap b=b.payment.paid.attributed := by
  have h (b : Case) (d : Inheritance.FileData) :
      (match Inheritance.own b d b.payment.move.date with
       | none => false
       | some u => u.qty==b.payment.paid.attributed)=true ↔
      ∃ u, Inheritance.own b d b.payment.move.date=some u ∧ u.qty=b.payment.paid.attributed := by
    cases Inheritance.own b d b.payment.move.date <;> simp
  simp only [admission,Bool.and_eq_true,Bool.not_eq_true',and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [h]
  constructor
  · rintro ⟨u,e,k⟩
    obtain ⟨a,p,rfl⟩ := (Inheritance.own_iff ..).mp e
    exact ⟨a,p,k⟩
  · rintro ⟨a,p,k⟩
    exact ⟨_,(Inheritance.own_iff ..).mpr ⟨a,p,rfl⟩,k⟩

theorem denied (begins b d) (o : Offer)
    (h : Refusal.stops b.payment.primary.b b.payment.i.surety o.request
        b.payment.move.date (duringTerm .atRefusal b begins o).denials=true) :
    admission begins b d (some o)=false := by
  have j : prevents b begins (some o)=true := by
    simp only [prevents,bar,Option.map,Bool.or_eq_true]
    exact .inr h
  simp [admission,j]

inductive From where
  | signing
  | start
  deriving Repr, DecidableEq

def since (w : From) (x : Lost.Link) :=
  match w with
  | .signing => x.signed
  | .start => x.starts

def Same (w : From) (b : Case) (d : Inheritance.FileData) (g : Scope) (x : Lost.Link) :=
  x.b=b.payment.primary.b ∧ x.p=b.payment.i.surety ∧
  x.signed=d.signed ∧ x.starts.day=b.payment.i.effectiveFrom ∧
  x.since.through (since w x)=true ∧
  x.changed.earlier b.payment.move.date=true ∧ x.changed.through b.cut=true ∧
  x.grantor=g.lien.provider ∧ x.pledge=g.lien.id ∧ x.securedDebt=g.lien.secured ∧
  Lost.linked x=true ∧ liveAt b x.starts x.starts=true ∧ liveAt b x.starts x.changed=true
instance (w b d g x) : Decidable (Same w b d g x) := by unfold Same;infer_instance

theorem together (w b d g x) (h : Same w b d g x) :
    other b g=true ∧ x.b.deal=b.payment.primary.b.deal ∧
      x.b.key=g.lien.secured ∧ x.owner=g.lien.provider ∧ x.affectedPledge=g.lien.id ∧
      x.relianceAsOf=some d.signed ∧ x.starts.earlier x.changed=true ∧
      x.changed.earlier b.payment.move.date=true ∧ x.changed.through b.cut=true := by
  obtain ⟨a,c,e,_,_,u,p,j,k,l,r,_⟩ := h
  obtain ⟨_,i,y,s,_,_,_,_,t,given⟩ := (Lost.ties ..).mp r
  refine ⟨reliance b g x c (by rw [a]) j r,by rw [a],s.trans l,i.trans j,
    y.symm.trans k,by rw [given,e],t,u,p⟩

end Dogma.Personal.Transfer.Collateral.Damage
