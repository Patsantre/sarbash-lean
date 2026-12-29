import Dogma.RiderTime

set_option autoImplicit false

namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime

def origin (i : Input) : Origin :=
  ⟨i.file.payment.i,i.file.payment.primary.b,i.old.lien,i.data.signed⟩



def Consistent (i : Input) : Prop :=
  i.facts.b=i.file.payment.primary.b ∧ i.facts.p=i.file.payment.i.surety ∧
  i.facts.citizen=i.file.payment.i.citizen ∧ i.facts.signed=i.data.signed ∧
  i.facts.pledge=i.old.lien.id ∧ i.facts.grantor=i.old.lien.provider ∧
  i.facts.securedDebt=i.old.lien.secured ∧ i.old.lien.secured=i.file.payment.primary.b.key ∧
  i.file.payment.primary.terms.security=some i.old.lien.id ∧
  {i.file.payment.secured with units:=i.file.payment.primary.b.units}=i.file.payment.primary.b

instance (i : Input) : Decidable (Consistent i) := by unfold Consistent; infer_instance




def visible (o : Origin) (cut : Moment) (x : Expectation) : Option Nat :=
  if x.instrument=o.deed.id ∧ x.holder=o.deed.surety ∧ x.loan=o.loan.key ∧
     x.deal=o.loan.deal ∧ x.security=o.lien.id ∧ x.forDate=o.signed ∧
     o.signed.through x.confirmed=true ∧ x.confirmed.through cut=true
  then some x.amount else none

theorem visible_iff (i x n) (h : Consistent i) :
    visible (origin i) i.file.cut x=some n ↔ Addresses i x ∧ x.amount=n := by
  obtain ⟨b,p,c,s,g,_⟩ := h
  simp [visible,origin,Addresses,b,p,c,s,g,and_assoc]

structure View where
  loss : Option Stamp
  decline : Option Stamp
  proved : Option Nat
  deriving Repr, DecidableEq


def inspect (l : Lost.Reading) (o : Origin) (r : Rider) (cut : Moment)
    (x : Option Expectation := none) : View :=
  ⟨stamp l o r cut .loss,stamp l o r cut .decline,x.bind (visible o cut)⟩

def View.forSubject (v : View) : Subject → Option Stamp
  | .loss => v.loss
  | .decline => v.decline

theorem subject_iff (l o r cut x q t b) :
    (inspect l o r cut x).forSubject q=some ⟨t,b⟩ ↔
    Agreement o r ∧ covers q r=true ∧ r.agreedAt.through cut=true ∧
      t=r.agreedAt ∧ Grounds l o q b := by
  cases q <;> exact stamp_iff ..

def observe (l : Lost.Reading) (i : Input) (r : Rider) (cut : Moment)
    (x : Option Expectation) : Option View :=
  if Consistent i then some (inspect l (origin i) r cut x) else none

theorem observe_iff (l i r cut x v) :
    observe l i r cut x=some v ↔ Consistent i ∧ inspect l (origin i) r cut x=v := by
  simp [observe]

theorem laterProof (l o r cut x) (h : cut.earlier x.confirmed=true) :
    inspect l o r cut (some x)=inspect l o r cut none := by
  have k : ¬ x.confirmed.through cut=true := by
    simp only [Moment.through_iff,Moment.before_iff] at h ⊢
    omega
  simp [inspect,visible,k]



theorem noBackflow (l i r cut x) (event : Lost.Event) (changed : Moment)
    (cause : Bool) (id : Key) (price : Net) (scope : Scope) (proofDate : Option Moment) :
    observe l {i with now:=scope, facts:={i.facts with
        event:=event, changed:=changed, affectedByK:=cause, affectedPledge:=id,
        now:=price, relianceAsOf:=proofDate}}
      r cut x = observe l i r cut x := by
  unfold observe
  split <;> rename_i h
  · exact (if_pos (show Consistent i from h)).symm
  · exact (if_neg (show ¬ Consistent i from h)).symm



structure Linked (i : Input) : Prop where
  same : Consistent i
  formed : Founded i.file.payment.i
  written : contract i.file.payment.i.formation=true
  selected : i.file.payment.i.selects i.file.payment.primary.b.key
    i.file.payment.primary.b.debtor i.file.payment.primary.b.creditor=true
  otherParty : other i.file i.old=true
  timely : i.facts.changed.through i.file.cut=true
  reliance : i.facts.relianceAsOf=some i.data.signed

theorem fromComparison (w l i v y) (h : y ∈ compare w l i v)
    (c : i.facts.citizen=i.file.payment.i.citizen) : Linked i := by
  obtain ⟨⟨z,⟨a,s,_⟩,t,_,o,_,cov,_⟩,_⟩ := (compare_iff ..).mp h
  obtain ⟨_,_,_,_,_,rel,_,_,cut⟩ := together _ _ _ _ _ s
  obtain ⟨b,p,d,_,_,_,_,g,k,u,link,_⟩ := s
  have secured := ((Lost.ties ..).mp link).2.2.2.1
  obtain ⟨_,_,law,eq⟩ := (Papers.convey_iff ..).mp t
  have sec := cov.1
  rw [← eq] at sec
  obtain ⟨_,_,conditions,_⟩ := (ordinary ..).mp a
  obtain ⟨_,_,_,_,_,written,_⟩ := conditions
  obtain ⟨f,sel,_,_,_,_,_,_,_,_,_,_,_,_,key⟩ := law
  refine ⟨⟨b,p,c,d,k,g,u,?_,sec,key.2⟩,f,written,sel,o,cut,rel⟩
  rw [← b,secured,u]

def topic (e : Lost.Event) : Subject := if e=.ended then .loss else .decline



theorem appliesAt_iff (i r) (h : Linked i) (dates : dated i.facts r=true)
    (id : r.term.instrument=i.file.payment.i.id) :
    Applies i.facts r.term ↔ Agreement (origin i) r ∧
      covers (topic i.facts.event) r=true ∧ i.facts.event≠.market := by
  obtain ⟨sign,start,eff,change⟩ := (dates_iff ..).mp dates
  have time : i.facts.signed.through r.term.effective=true := by
    simp only [Moment.through_iff] at start eff ⊢
    omega
  obtain ⟨b,p,_,s,k,_,_,secured,_⟩ := h.same
  obtain ⟨op,oc⟩ := (other_iff ..).mp h.otherParty
  rw [s] at sign start time
  have atSig := sign.symm
  cases ev : i.facts.event <;>
    simp [Applies,Agreement,origin,topic,covers,ev,b,p,s,k,h.formed,h.written,
      h.selected,secured,op,oc,id,atSig,start,eff,time,change,and_assoc,and_left_comm,and_comm]

end Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime
