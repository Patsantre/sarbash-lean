import Dogma.InsurerAgent

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
open Liability
open Dogma.One.Injury.Title

def decideAt (i : Dossier) (s : Certificate) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  if audit i f ns u t then
    match (Damage.report i s u).answer with
    | .allocation b _ => answers (Damage.documents i s) (exposure i b) (feed f i.disbursements) u t
    | _ => []
  else []

structure Report where
  original : Dossier
  authority : Recipient.File
  notes : List Finding
  previous : Decision
  admitted : Bool
  recognized : List Tranche
  separate : List Tranche
  values : List Result

def read (i : Dossier) (s : Certificate) (f : Recipient.File) (ns : List Finding) (u t : Moment) : Report :=
  let xs := seen i.disbursements u
  ⟨i,f,ns,inspect i s ns u t,audit i f ns u t,accepted f xs,denied f xs,decideAt i s f ns u t⟩

theorem original (i s f ns u t) :
    (read i s f ns u t).original=i ∧ (read i s f ns u t).authority=f ∧
    (read i s f ns u t).notes=ns ∧ (read i s f ns u t).previous=inspect i s ns u t ∧
    (read i s f ns u t).previous.damage.payments=(seen i.disbursements u).map Tranche.receipt ∧
    (read i s f ns u t).recognized.map (project f)=seen (feed f i.disbursements) u :=
  ⟨rfl,rfl,rfl,rfl,rfl,(see ..).symm⟩

def EvidenceFor (i : Dossier) (s : Certificate) (f : Recipient.File) (ns : List Finding)
    (u t : Moment) (r : Result) (b : Bond) :=
  Checked i f ns u t ∧ Priced i u b ∧ i.interest.legal=.ordinary ∧
    Allowed (Damage.documents i s) (exposure i b) (feed f i.disbursements) u t r

theorem outputs (i s f ns u t r) :
    r∈(read i s f ns u t).values ↔ ∃ b, EvidenceFor i s f ns u t r b := by
  change r∈decideAt i s f ns u t ↔ _
  constructor
  · unfold decideAt
    split
    · next ok =>
      split
      · next b _ e =>
        obtain ⟨p,a,_⟩ := (Damage.joined ..).mp e
        exact fun m => ⟨b,(audit_iff ..).mp ok,p,a,(Batch.answers_iff ..).mp m⟩
      · simp
    · simp
  · rintro ⟨b,k,p,a,q⟩
    have h := (Damage.joined i s u b _).mpr ⟨p,a,rfl⟩
    rw [decideAt,if_pos ((audit_iff ..).mpr k),h]
    exact (Batch.answers_iff ..).mpr q

theorem route {i s f ns u t r} (h : r∈(read i s f ns u t).values)
    {x} (m : x∈side i u) (a : Recipient.Attained f x.receipt) (w : Recipient.Reading) :
    Positive i.contract.creditor ns t x ∧
    Recipient.routed w f x.receipt [] u=some (settle i.contract.units x.receipt.what.units) ∧
    x ∈ (read i s f ns u t).recognized ∧ x ∉ (read i s f ns u t).separate := by
  obtain ⟨_,k,_⟩ := (outputs ..).mp h
  have j := (others_iff ..).mp m
  have clock := ((seen_iff ..).mp j.1).2
  rcases k.2.2.2.2 _ m with ⟨_,_,_,_,p,b,g⟩ | ⟨n,_⟩
  · have y := Agency.route w f x.receipt u b g
    rw [if_pos clock,k.1] at y
    refine ⟨p,y,?_,?_⟩ <;> simp [read,accepted,denied,List.mem_filter,j.1,(Recipient.arrives_iff ..).mpr a]
  · contradiction

theorem accounting {i s f ns u t r} (h : r∈(read i s f ns u t).values) :
    r.received + given (read i s f ns u t).separate=given (seen i.disbursements u) ∧
    r.proved = given (documented t (seen (feed f i.disbursements) u)) := by
  obtain ⟨_,_,_,_,a⟩ := (outputs ..).mp h
  have m := ((Batch.member ..).mp ((Batch.answers_iff ..).mpr a)).2.2.2.2
  rw [← m]
  change given (seen (feed f i.disbursements) u)+given (denied f (seen i.disbursements u)) =
    given (seen i.disbursements u) ∧ _=_
  exact ⟨by rw [see,sums],rfl⟩

theorem balances {i s f ns u t r} (h : r∈(read i s f ns u t).values) :
    ∃ b, Priced i u b ∧ r.proved ≤ r.received ∧ r.received ≤ i.contract.units ∧
      r.supported.credited ≤ r.actual.credited ∧
      r.actual.credited + r.original.b.units=b.units ∧
      r.insurer.b.units=r.actual.credited ∧
      (r.actual.credited>0 ↔ r.covered=true ∧ r.responsible=true ∧
        0<r.received ∧ 0<b.units) := by
  obtain ⟨b,_,v,_,a⟩ := (outputs ..).mp h
  obtain ⟨p,c,l,g,y,_,x⟩ := limits ((Batch.answers_iff ..).mpr a)
  exact ⟨b,v,p,c,l,g,y,x⟩



theorem dateOnly {i s f ns u t r} (h : r∈(read i s f ns u t).values)
    (ms : List Finding) (v : Moment) (late : u.through v=true) (ok : Checked i f ms u v) :
    ∃ q∈(read i s f ms u v).values, q.covered=r.covered ∧ q.responsible=r.responsible ∧
      q.received=r.received ∧ q.actual=r.actual ∧ q.original=r.original ∧ q.insurer=r.insurer := by
  obtain ⟨b,_,p,k,a⟩ := (outputs ..).mp h
  obtain ⟨q,g,z⟩ := laterProof ((Batch.answers_iff ..).mpr a) v late
  exact ⟨q,(outputs ..).mpr ⟨b,ok,p,k,(Batch.answers_iff ..).mp g⟩,z⟩


end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent
