import Dogma.DefencePart



set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

structure Answer where
  title : Bond
  returned : Nat
  unpaid : Nat
  requested : Nat
  plea : Outcome
  deriving Repr, DecidableEq

def fill (p : Dossier) (r : Item Bond) (b : Bond) (z : Outcome) : Answer :=
  ⟨b,paid p r b,(balance b r.time (seen p r)).openAmount,r.what.units,z⟩

def decidePart (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut) :=
  (inspect c a h x w v r d p).map fun y => fill p r y.1 (resolve h d r.time cut y.2)

def Facts (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (p : Dossier) (cut : Cut) (u : Answer) :=
  Admitted c a h x r d p u.title ∧ Meaning c h w v r d cut u.plea ∧
  Received u.title r.time (seen p r) u.returned ∧ u.unpaid + u.returned = u.title.units ∧
    u.requested = r.what.units

theorem result (c a h x w v r d p cut u) :
    decidePart c a h x w v r d p cut = some u ↔ Facts c a h x w v r d p cut u := by
  rw [decidePart,Option.map_eq_some']
  constructor
  · rintro ⟨⟨b,k⟩,y,rfl⟩
    obtain ⟨u,loss⟩ := (inspect_iff ..).mp y
    exact ⟨u,(resolve_iff loss _).mp rfl,(received_iff ..).mp rfl,(allocation u).2.1,rfl⟩
  · rintro ⟨ok,m,q,b,g⟩
    have i : ∃ k : Bool, k = true ↔ Forfeit c h w v d := by
      by_cases z : Forfeit c h w v d
      · exact ⟨true,iff_of_true rfl z⟩
      · exact ⟨false,iff_of_false Bool.false_ne_true z⟩
    obtain ⟨k,i⟩ := i
    refine ⟨(u.title,k),(inspect_iff ..).mpr ⟨ok,i⟩,?_⟩
    have j := (resolve_iff i u.plea).mpr m
    have e : paid p r u.title = u.returned := (received_iff ..).mpr q
    have v1 := (allocation ok).2.1
    rw [e] at v1
    have v2 := Nat.add_right_cancel (v1.trans b.symm)
    simp only [fill,j,e,v2,←g]

theorem scope_of_answer {c a h x w v r d p cut u}
    (ok : decidePart c a h x w v r d p cut = some u) :
    0 < u.requested ∧ u.requested ≤ u.unpaid ∧
    u.unpaid + u.returned = OriginalReceipt.booked c a ∧
    u.title = {c.original with creditor:=c.i.surety,units:=OriginalReceipt.booked c a} := by
  obtain ⟨f,_,pay,sum,n⟩ := (result ..).mp ok
  obtain ⟨amt,eq,sz,pos⟩ := allocation f
  have z : paid p r u.title = u.returned := (received_iff ..).mpr pay
  rw [z] at eq
  rw [Nat.add_right_cancel (eq.trans sum.symm)] at sz
  exact ⟨n.symm ▸ pos,n.symm ▸ sz,sum.trans amt,by rw [←amt];exact f.2.2.2.2.1.2.2.2.2.2⟩

theorem plea_iff (c a h x w v r d p cut z) :
    (∃ u, decidePart c a h x w v r d p cut = some u ∧ u.plea = z) ↔
    (∃ b, Admitted c a h x r d p b) ∧ Meaning c h w v r d cut z := by
  simp only [result]
  constructor
  · rintro ⟨u,⟨k,f,_⟩,rfl⟩; exact ⟨⟨_,k⟩,f⟩
  rintro ⟨⟨b,k⟩,f⟩
  exact ⟨fill p r b z,⟨k,f,(received_iff ..).mp rfl,(allocation k).2.1,rfl⟩,rfl⟩

theorem silent (c a h x w v r d p cut) (no : Omission.Absent h.raw) :
    (∃ u, decidePart c a h x w v r d p cut = some u ∧ u.plea = .mayRaise) ↔
    (∃ b, Admitted c a h x r d p b) ∧ InForce h d r.time ∧ Within h d cut := by
  rw [plea_iff,Meaning]
  refine ⟨fun ⟨a,b,g,_⟩ => ⟨a,b,g⟩,?_⟩
  rintro ⟨⟨b,k⟩,j,l⟩
  refine ⟨⟨b,k⟩,j,l,?_⟩
  rintro ⟨_,e,_⟩
  obtain ⟨_,_,_,_,title,_⟩ := k
  have t := (trigger_iff title.1 w).mpr e
  rw [← Surplus.service,Omission.silent _ no w] at t
  contradiction

theorem same {c a h x r d p}
    (all : WithinTitle c a h r d p r.what)
    (full : r.what.units = OriginalReceipt.booked c a) (w v cut z) :
    (∃ u, decidePart c a h x w v r d p cut = some u ∧ u.plea = z) ↔
    decideCase c a h x w v r d cut = some z := by
  rw [plea_iff,decision_iff]
  have eq : (∃ b, Admitted c a h x r d p b) ↔ Frame c a h x r d := by
    constructor
    · rintro ⟨b,k⟩
      have amt := (allocation k).1
      obtain ⟨reg,f,l,i,t,g⟩ := k
      have j := g.2.2.2.2.1
      rw [full,←amt] at j
      have z : b = r.what := j
      exact ⟨reg,f,l,i,z ▸ t⟩
    rintro ⟨k,f,l,i,t⟩
    exact ⟨_,k,f,l,i,t,all⟩
  rw [eq]

end Dogma.Personal.Alert.AfterPayment.Fraction
