import Dogma.InsurerConfirmations

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations
open Liability
open Dogma.One.Injury.Title

def decideAt (i : Dossier) (s : Certificate) (f : Recipient.File) (ns : List Finding) (u t : Moment) :=
  if audit i f ns u t then
    match (Damage.report i s u).answer with
    | .allocation b _ => answers (Damage.documents i s) (exposure i b) (feed f i.disbursements) u t
    | _ => []
  else []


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



theorem preserve {i s f ns u t r} (h : r∈(Agent.read i s f ns u t).values) :
    r∈(read i s f ns u t).values := by
  obtain ⟨b,h,p,a,j⟩ := (Agent.outputs ..).mp h
  exact (outputs ..).mpr ⟨b,oldAudit h,p,a,j⟩

theorem stable (i s f ns ms u t)
    (h : ∀ x∈side i u, ∀ n, n ∈ visible ns t x ↔ n ∈ visible ms t x) :
    (read i s f ns u t).values=(read i s f ms u t).values := by
  have eq : audit i f ns u t = audit i f ms u t := by
    have a := (audit_iff i f ns u t).trans ((sameInformation i f ns ms u t h).trans
      (audit_iff i f ms u t).symm)
    cases e : audit i f ns u t <;> cases d : audit i f ms u t <;> simp_all
  change decideAt i s f ns u t=decideAt i s f ms u t
  unfold decideAt
  rw [eq]

theorem duplicate (i s f ns u t) :
    (read i s f (ns++ns) u t).values=(read i s f ns u t).values := by
  apply stable
  intro x _ n
  have mem (ys : List Finding) : n ∈ ys ++ ns ↔ n ∈ ys ∨ n ∈ ns := by
    induction ys with
    | nil => simp
    | cons z zs ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]
  simp only [visible_iff,mem,or_self]



theorem equivalent (i s f ns ms u t) (a : Checked i f ns u t) (b : Checked i f ms u t) :
    (read i s f ns u t).values=(read i s f ms u t).values := by
  change decideAt i s f ns u t=decideAt i s f ms u t
  unfold decideAt
  rw [if_pos ((audit_iff ..).mpr a),if_pos ((audit_iff ..).mpr b)]

end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations
