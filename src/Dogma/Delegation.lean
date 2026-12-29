import Dogma.Staff
set_option autoImplicit false
namespace Dogma.Redress.Actors

inductive Role where | voluntary | entrusted (known : Bool) deriving DecidableEq, Repr




def route (v : Defects.Reading) (d p : Person) (r : Role) (law defect : Evidence) : Destination :=
  match r with
  | .voluntary =>
    match defect with
    | .yes => Destination.party p | .no => .absent | .unknown => .needFact | .conflict => .conflict
  | .entrusted _ =>
    if law==.conflict || (v==.literal && defect==.conflict) then .conflict
    else if law==.yes || (v==.literal && defect==.yes) then .party p
    else if law==.unknown then .needLaw
    else if v==.literal && defect==.unknown then .needFact else .party d

theorem context (d p r a b x) : route .context d p r a b=.party x ↔
    (r=.voluntary ∧ b=.yes ∧ p=x) ∨
    (∃ k, r=.entrusted k) ∧ ((a=.yes ∧ p=x) ∨ (a=.no ∧ d=x)) := by
  cases r <;> cases a <;> cases b <;> simp [route]
theorem hidden (v d p a b) :
    route v d p (.entrusted true) a b=route v d p (.entrusted false) a b := rfl

theorem connection (c : Defects.Case) (v : Defects.Reading) (k : Bool) (bad : Defects.Bad c)
    (out : Actor.Outsider c.frame) (h : Actor.Commissioned c.frame) :
    route v c.frame.principal.debtor c.frame.proposal.what.giver (.entrusted k)
      (Evidence.ofOption (some c.otherStatute)) .yes =
    ((Defects.quality v c).map Destination.party).getD .absent := by
  simp only [Defects.quality,(Defects.bad_iff c).mpr bad,Defects.target,
    (Actor.remote_iff ..).mpr out,(Actor.assigned_iff ..).mpr h,h.1,Defects.statute]
  cases c.otherStatute <;> cases v <;> rfl



def incidentFor (i : Incident) (p : Person) :=
  {i with debt:={i.debt with debtor:=p}}


def onAssumption (z : Destination) (i : Incident) (a : Fault.File) (t : Moment)
    (l : Loss) (p : Person) :=
  if z==Destination.party p && l.responsibleFor==i.debt.debtor &&
      p != i.debt.creditor && a.breach==incidentFor i p then
    Fault.award .business .text a t {l with responsibleFor:=p}
  else none

theorem costOf_iff (z i a t l p b) : onAssumption z i a t l p=some b ↔
    z=.party p ∧ l.responsibleFor=i.debt.debtor ∧ p≠i.debt.creditor ∧
    a.breach=incidentFor i p ∧ Fault.liable (Fault.resolve .business .text a t)=.yes ∧
    Interest a.breach t {l with responsibleFor:=p} ∧
    l.id≠a.breach.debt.key ∧ newDuty a.breach {l with responsibleFor:=p}=b := by
  unfold onAssumption
  rw [Defects.if_result]
  simp [Fault.attach,and_assoc]


def cost (z : Destination) (a : Fault.File) (t : Moment) (l : Loss) (p : Person) :=
  onAssumption z a.breach a t l p
theorem payee (z a t l p b) : cost z a t l p=some b ↔
    z=.party p ∧ l.responsibleFor=a.breach.debt.debtor ∧ p≠a.breach.debt.creditor ∧
    a.breach.debt.debtor=p ∧ Fault.liable (Fault.resolve .business .text a t)=.yes ∧
    Interest a.breach t {l with responsibleFor:=p} ∧
    l.id≠a.breach.debt.key ∧ newDuty a.breach {l with responsibleFor:=p}=b := by
  have eq : a.breach=incidentFor a.breach p ↔ a.breach.debt.debtor=p := by
    constructor
    · exact fun e => congrArg (fun k => k.debt.debtor) e
    intro h
    rw [← h];rfl
  simp only [cost,costOf_iff,eq]

theorem directed (z i a t l p b) (h : onAssumption z i a t l p=some b) :
    b.debtor=p ∧ b.creditor=i.debt.creditor ∧ b.debtor≠b.creditor ∧ b.units=l.units := by
  obtain ⟨_,_,ne,e,_,_,_,rfl⟩ := (costOf_iff ..).mp h
  simp [newDuty,e,incidentFor,ne]
theorem single (z a t l p q b c) (x : cost z a t l p=some b) (y : cost z a t l q=some c) :
    p=q ∧ b=c ∧ b.debtor=p ∧ b.units=l.units := by
  have yes := directed _ _ _ _ _ _ _ x
  obtain ⟨rfl,_⟩ := (payee ..).mp x
  obtain ⟨e,_⟩ := (payee ..).mp y
  cases e
  exact ⟨rfl,Option.some.inj (x.symm.trans y),yes.1,yes.2.2.2⟩

inductive Issue where
  | quality (v : Defects.Reading)
  | omission (proof : Defects.Link)

def causeAt (c : Defects.Case) : Issue → Incident
  | .quality _ => ⟨c.frame.principal,c.frame.proposal.time,.defective⟩
  | .omission _ => ⟨c.frame.principal,c.deadline,.missing⟩

def against (c : Defects.Case) : Issue → Option Person
  | .quality v => Defects.quality v c
  | .omission e => Defects.because c e

inductive Act where
  | transfer (entry : Item Delivery)
  | failure (order : Key) (performer : Person)
  deriving DecidableEq, Repr

def subjectOf (c : Defects.Case) : Issue → Act
  | .quality _ => .transfer c.frame.proposal
  | .omission e => .failure e.order e.performer

structure Dossier where
  act : Act
  file : Fault.File
  principal : Bond
  deriving DecidableEq, Repr



def costOf (c : Defects.Case) (q : Issue) (a : Dossier) (l : Loss) (p : Person) :=
  if a.act=subjectOf c q ∧ a.principal=c.frame.principal then onAssumption (((against c q).map Destination.party).getD .absent)
    (causeAt c q) a.file c.asOf l p else none

theorem supported (c q a l p b) : costOf c q a l p=some b ↔
    (a.act=subjectOf c q ∧ a.principal=c.frame.principal) ∧ against c q=some p ∧ l.responsibleFor=c.frame.principal.debtor ∧
    p≠c.frame.principal.creditor ∧ a.file.breach=incidentFor (causeAt c q) p ∧
    Fault.liable (Fault.resolve .business .text a.file c.asOf)=.yes ∧
    Interest a.file.breach c.asOf {l with responsibleFor:=p} ∧
    l.id≠a.file.breach.debt.key ∧ newDuty a.file.breach {l with responsibleFor:=p}=b := by
  rw [costOf,Defects.if_result,costOf_iff]
  cases k : against c q <;> cases q <;> simp [causeAt]

theorem belongs (c q a l p b) (ok : costOf c q a l p=some b) :
    b.debtor=p ∧ b.creditor=c.frame.principal.creditor ∧ b.units=l.units ∧
    b.deal=c.frame.principal.deal ∧ b.source=c.frame.principal.key ∧
    a.file.breach.event=(causeAt c q).event ∧ a.file.breach.debt.basis=c.frame.principal.basis := by
  obtain ⟨_,_,_,_,j,_,_,_,rfl⟩ := (supported ..).mp ok
  have g := ((supported ..).mp ok).2.2.2.2.2.2.1
  have d := g.2.2.1
  cases q <;> simp [newDuty,j,incidentFor,causeAt] at d ⊢ <;> exact d

theorem uniqueParty (c q a f l p r b d)
    (x : costOf c q a l p=some b) (y : costOf c q f l r=some d) : p=r ∧ b=d := by
  have u := ((supported ..).mp x).2
  have v := ((supported ..).mp y).2
  have k := Option.some.inj (u.1.symm.trans v.1)
  subst r
  have j := u.2.2.2.1.trans v.2.2.2.1.symm
  exact ⟨rfl,u.2.2.2.2.2.2.2.symm.trans (by rw [j];exact v.2.2.2.2.2.2.2)⟩

inductive Consent where | byStructure | alwaysOriginal deriving Repr, DecidableEq



def consent (v : Consent) (a : Assumption.Pact) (xs : List Person) (creditor : Bool) :=
  Assumption.agrees .originalParties a xs .group &&
  (a.signers != .debtors || creditor) &&
  (v==.byStructure || decide (a.ref.original ∈ xs))

theorem difference (a xs c) :
    (consent .byStructure a xs c=true ∧ consent .alwaysOriginal a xs c=false) ↔
    Assumption.Valid .originalParties a xs ∧ a.signers=.creditorAndIncoming ∧ a.ref.original ∉ xs := by
  constructor
  · rintro ⟨u,n⟩
    have h : a.ref.original ∉ xs := by
      intro j
      have bad : consent .alwaysOriginal a xs c=true := by
        simpa [consent,j] using u
      simp [n] at bad
    simp [consent,Assumption.signature] at u
    refine ⟨u.1,?_,h⟩
    have k := u.1
    cases s : a.signers <;> simp [Assumption.Valid,s,h] at k ⊢
  rintro ⟨g,w,h⟩
  simp [consent,Assumption.signature,g,w,h]

theorem voices :
    let accept := Assumption.Trials.pact .creditorAndIncoming
    let swap := Assumption.Trials.two
    consent .byStructure accept [1,7] true=true ∧ consent .alwaysOriginal accept [1,7] true=false ∧
    consent .alwaysOriginal accept [1,7,6] true=true ∧
    consent .byStructure swap [6,7] false=false ∧ consent .alwaysOriginal swap [6,7] false=false ∧
    consent .byStructure swap [6,7] true=true ∧
    Assumption.oweDelivery .delegate Assumption.Trials.original 7=[Assumption.Trials.original] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors
