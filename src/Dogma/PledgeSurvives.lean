import Dogma.PledgeBelongs
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current
open Denial Promise



structure Party where
  now : Person
  event : Moment
  since : Moment
  deriving DecidableEq, Repr

def Different (i : Input) (p : Party) :=
  p.now≠i.file.payment.i.surety ∧ i.file.payment.i.creditor≠p.now




def current (f : Frame) (p : Party) :=
  {f with i:={f.i with debtor:=p.now},b:={f.b with debtor:=p.now}}

theorem survives (i p t) (orig : Attached i) (other : Different i p) :
    let f := Inheritance.before i.file i.data t
    eligible (current f p)=eligible f ∧ demand .ordinary (current f p)=Inheritance.own i.file i.data t := by
  have eq : eligible (current (Inheritance.before i.file i.data t) p)=
      eligible (Inheritance.before i.file i.data t) := by
    apply Bool.eq_iff_iff.mpr
    rw [threshold,threshold]
    obtain ⟨valid,who,cred,covers,_⟩ := orig
    obtain ⟨x,y,z,w,k⟩ := valid
    obtain ⟨u,v⟩ := other
    constructor
    · rintro ⟨_,m,_⟩
      exact ⟨⟨x,y,z,w,k⟩,m,who,cred,covers⟩
    rintro ⟨_,m,_⟩
    exact ⟨⟨u,y,v,w,k⟩,m,rfl,cred,covers⟩
  refine ⟨eq,?_⟩
  unfold Inheritance.own demand
  rw [eq]
  rfl

theorem recourse (i p t r) (orig : Attached i) (other : Different i p) :
    demand .ordinary (current (Inheritance.before i.file i.data t) p)=some r ↔
    Inheritance.Conditions i.file i.data t ∧ 0<Inheritance.cap i.file ∧
    r=⟨i.file.payment.i.creditor,i.file.payment.i.surety,i.file.payment.i.id,
       i.file.payment.primary.b.key,.money i.data.currency,Inheritance.cap i.file⟩ := by
  rw [(survives _ _ t orig other).2,Inheritance.own_iff]



def recipient (i : Input) (p : Party) :=
  let b := i.file
  let f := b.payment
  {i with file:={b with payment:={f with primary:=
    {f.primary with b:={f.primary.b with debtor:=p.now}}}}}

theorem unchanged (i p) :
    (recipient i p).file.payment.i=i.file.payment.i ∧
    (recipient i p).file.payment.paid=i.file.payment.paid ∧
    (recipient i p).offer=i.offer ∧
    (recipient i p).file.payment.primary.b={i.file.payment.primary.b with debtor:=p.now} :=
  ⟨rfl,rfl,rfl,rfl⟩

end Dogma.Personal.Transfer.Collateral.Damage.Current
