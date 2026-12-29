import Dogma.InsurerAllWires
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee
open Liability
open Dogma.One.Injury.Title

theorem whole {i s ns u t r} (h : r∈(inspect i s ns u t).answers) :
    Dogma.Received i.contract u (inspect i s ns u t).damage.payments r.received ∧
    Dogma.Received i.contract u ((documented t (seen i.disbursements u)).map Tranche.receipt)
      r.proved := by
  obtain ⟨b,_,_,_,a⟩ := (answers_iff ..).mp h
  obtain ⟨_,_,_,_,w,p,_⟩ := a
  change Dogma.Received i.contract u ((seen i.disbursements u).map Tranche.receipt) _ ∧ _
  unfold direct at w p
  rw [seen_keep] at w p
  rw [document_keep] at p
  exact ⟨(receipt_iff i.contract u _ _).mpr w,(receipt_iff i.contract u _ _).mpr p⟩

theorem balances {i s ns u t r} (h : r∈(inspect i s ns u t).answers) :
    ∃ b, Priced i u b ∧ r.proved ≤ r.received ∧ r.received ≤ i.contract.units ∧
      r.supported.credited ≤ r.actual.credited ∧
      r.actual.credited + r.original.b.units=b.units ∧
      r.insurer.b.units=r.actual.credited ∧
      (r.actual.credited>0 ↔ r.covered=true ∧ r.responsible=true ∧
        0<r.received ∧ 0<b.units) := by
  obtain ⟨b,_,v,_,a⟩ := (answers_iff ..).mp h
  obtain ⟨p,c,l,g,y,_,x⟩ := limits ((Batch.answers_iff ..).mpr a)
  exact ⟨b,v,p,c,l,g,y,x⟩



theorem dateOnly {i s ns u t r} (h : r∈(inspect i s ns u t).answers)
    (ms : List Finding) (v : Moment) (late : u.through v=true) (ok : Audited i ms u v) :
    ∃ q∈(inspect i s ms u v).answers, q.covered=r.covered ∧ q.responsible=r.responsible ∧
      q.received=r.received ∧ q.actual=r.actual ∧ q.original=r.original ∧ q.insurer=r.insurer := by
  obtain ⟨b,_,p,k,a⟩ := (answers_iff ..).mp h
  obtain ⟨q,g,z⟩ := laterProof ((Batch.answers_iff ..).mpr a) v late
  exact ⟨q,(answers_iff ..).mpr ⟨b,ok,p,k,(Batch.answers_iff ..).mp g⟩,z⟩

theorem retain (p : Person) (xs : List Tranche)
    (h : ∀ x∈xs, x.receipt.what.recipient=p) : keep p xs=xs ∧ others p xs=[] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have e : toHolder p x=true := by simp [toHolder,h x (by simp)]
    obtain ⟨a,b⟩ := ih fun y m => h y (by simp [m])
    unfold keep others at *
    simp [List.filter,e,a,b]

theorem unchanged {i s u t r} (h : r∈fromDamage i s u t) (ns : List Finding) :
    (inspect i s ns u t).answers=fromDamage i s u t ∧
    (inspect i s ns u t).otherWires=[] ∧ (inspect i s ns u t).audit=true := by
  obtain ⟨b,_,_,a⟩ := (fromDamage_iff ..).mp h
  obtain ⟨_,order,uniq,_,rows⟩ := a.2.1
  have all (x) (m : x ∈ seen i.disbursements u) :
      x.receipt.what.recipient=i.contract.creditor :=
    (rows x m).1.2.1.2.2.1.2.1.symm
  obtain ⟨g,p⟩ := retain i.contract.creditor _ all
  have k : side i u=[] := p
  have ok : review i ns u t=true :=
    (audited_iff ..).mpr ⟨order,uniq,by rw [k]; simp⟩
  refine ⟨?_,p,ok⟩
  change calculated i s ns u t=fromDamage i s u t
  rw [calculated,if_pos ok,fromDamage]
  cases (Damage.report i s u).answer <;> simp only [Batch.answers,direct,seen_keep,g]

theorem lastCent {i s ns u t r} (h : r∈(inspect i s ns u t).answers) (n) :
    r.received=n ↔ Dogma.Received i.contract u
      ((seen i.disbursements u).map Tranche.receipt) n := by
  have m : Dogma.Received i.contract u ((seen i.disbursements u).map Tranche.receipt)
      r.received := (whole h).1
  rw [←received_iff] at m ⊢
  rw [m]

end Dogma.Cession.Policy.Insurance.Batch.Payee
