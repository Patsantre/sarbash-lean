import Dogma.RestitutionRegister



set_option autoImplicit false
namespace Dogma.One.History.Power
open Priority

structure File where
  deal : Deal
  paid : Item Delivery
  invalid : Option Bool
  returnOrder : Option (Item Delivery)
  deriving Repr, DecidableEq

def source (f : File) (t : Moment) :=
  f.invalid==some true && f.returnOrder==some f.paid && f.paid.deal==f.deal &&
  f.paid.time.through t && f.paid.what.giver != f.paid.what.recipient &&
  decide (0<f.paid.what.units)

def Source (f : File) (t : Moment) :=
  f.invalid=some true ∧ f.returnOrder=some f.paid ∧ f.paid.deal=f.deal ∧
  f.paid.time.through t=true ∧ f.paid.what.giver≠f.paid.what.recipient ∧
  0<f.paid.what.units

theorem source_iff (f t) : source f t=true ↔ Source f t := by
  simp [Source,source,and_assoc]

theorem reverse (f t) (h : Source f t) :
    disclosed (.returned f.paid true)=some (Gain.restore f.paid) ∧
    Gain.restore f.paid∈Gain.restitute f.deal true [f.paid] ∧
    (Gain.restore f.paid).debtor=f.paid.what.recipient ∧
    (Gain.restore f.paid).creditor=f.paid.what.giver := by
  obtain ⟨_,_,g,_,a,p⟩ := h
  simp [disclosed,Gain.restitute,g,a,p,Gain.restore]

def consult (f : File) (t : Moment) (i : Issue) (q : Inquiry) :=
  if source f t then One.review ⟨.returned f.paid true,i,q⟩ else none

theorem reach (f t i q) :
    consult f t i q = some (Gain.restore f.paid,.consider (.reached .obligation (.resolved (standard i)))) ↔
    Source f t ∧ q.needed=true ∧ q.specific=.missing ∧ q.otherLaw=.missing ∧
      q.clashWithNature=false := by
  cases h : source f t
  · simp [consult,h,←source_iff]
  · have m := (source_iff ..).mp h
    simp only [consult,h,if_true]
    exact (One.consult_iff ⟨.returned f.paid true,i,q⟩ (Gain.restore f.paid)).trans
      (by simp [m,(reverse _ _ m).1,Subsidiary,subject,layer,special_free,and_assoc])

def suitable (f : File) (t : Moment) (q : Inquiry) (a : Item Pact) :=
  source f t && Register.belongs f.paid a && a.time.through t &&
    mayAgree q a.what.accord && inKind a.what.accord.exchange && decide (0<a.what.accord.size)

theorem conditions (f t q a) : suitable f t q a=true ↔
    Source f t ∧ Register.belongs f.paid a=true ∧ a.time.through t=true ∧
    Subsidiary .restitution q ∧ a.what.accord.harmsOthers=false ∧
    a.what.accord.harmsPublic=false ∧
    ((∃ i,a.what.accord.exchange=.thing i) ∨ ∃ j,a.what.accord.exchange=.money j) ∧
    0<a.what.accord.size := by
  simp [suitable,source_iff,mayAgree,accesses_iff,inKind_iff,and_assoc]

def assent (f : File) (t : Moment) (q : Inquiry) (a : Item Pact) :=
  suitable f t q a && a.what.accord.given

theorem agreed (f t q a) : assent f t q a=true ↔
    suitable f t q a=true ∧ Substitute.Mutual (Gain.restore f.paid) (termsOf a) t := by
  by_cases h : suitable f t q a=true
  · obtain ⟨⟨_,_,_,_,ne,pos⟩,v,u,_⟩ := (conditions ..).mp h
    obtain ⟨_,_,k,x,y,_⟩ := (Register.belongs_iff ..).mp v
    simp [assent,h,Substitute.Mutual,Gain.restore,termsOf,k,x,y,u,pos,Ne.symm ne]
  · simp [assent,h]

def decision (f : File) (t : Moment) (q : Inquiry) (ps : List (Item Pact)) (k : Key)
    (r : Register.Receipt) :=
  if source f t then Register.review f.paid q ps k r t else Register.Reply.noSource

theorem joined (f t q ps k r u) : decision f t q ps k r=.assessed (.ended u) ↔
    Source f t ∧ r.purpose=k ∧ r.act.time.through t=true ∧
    ∃ a, Register.select ps k t=[a] ∧ connected f.paid a r.act t=true ∧
      mayAgree q a.what.accord=true ∧
      Substitute.ends (Gain.restore f.paid) (asEpisode a r.act) t=true ∧ r.act.time=u := by
  cases h : source f t
  · simp [decision,h,←source_iff]
  · have m := (source_iff ..).mp h
    obtain ⟨_,_,_,d,p,n⟩ := (source_iff ..).mp h
    simp only [decision,h,if_true,Register.closed,m,d,p,n,true_and]
    simp only [fun a => common f.paid a r.act t q p n,and_assoc]
    simp [p]

theorem mandatory (f t q ps k r u) (ok : decision f t q ps k r=.assessed (.ended u)) :
    ∃ a, Register.select ps k t=[a] ∧ assent f t q a=true ∧
      a.time.through u=true ∧ u.through t=true := by
  obtain ⟨s,_,d,a,j,c,g,k0,rfl⟩ := (joined ..).mp ok
  obtain ⟨i,_l,_w,b,z,m,n,h,after,_⟩ := (connected_iff ..).mp c
  have times := (Register.selected ..).mp (show a ∈ Register.select ps k t by simp [j])
  have v := (Register.belongs_iff ..).mpr ⟨i,b,z,m,n,h⟩
  obtain ⟨mu,gi⟩ := (Substitute.by_substitute (Gain.restore f.paid) (asEpisode a r.act) t rfl).mp k0
  have property := gi.2.2.2.2.2.2.1
  have pos := gi.2.2.2.2.2.2.2.2.1
  have kind : inKind a.what.accord.exchange=true := (inKind_iff ..).mpr property
  have selected : suitable f t q a=true := by
    have size : 0<a.what.accord.size := pos
    simp [suitable,(source_iff ..).mpr s,v,times.2.2,g,kind,size]
  exact ⟨a,j,(Bool.and_eq_true ..).mpr ⟨selected,mu.1⟩,after,d⟩

end Dogma.One.History.Power
