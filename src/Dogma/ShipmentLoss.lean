import Dogma.ShipmentTests
import Dogma.ReceiverProof


set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Shipment.Cost
open DefaultTime

def slot (x : Inquiry) : Delay.Calendar :=
  let t := x.stock.time
  ⟨x.b,x.limit,[],[⟨x.b,⟨0,x.b.units⟩,t,⟨t.day,t.pos+1⟩,true,false⟩]⟩

theorem held (x) (g : assess x=some true) (n : Nat) (k : n<x.b.units) :
    Delay.creditor (slot x) n x.stock.time=true ∧ Delay.lateDebt (slot x) n x.stock.time=false ∧
      creditorLate (facts x)=true := by
  have p : Delay.prevents (slot x) n x.stock.time=true := by
    simp [Delay.prevents,slot,Delay.affects,Delay.Part.fits,Delay.Part.covers,Delay.ongoing,
      Moment.before_iff,Moment.through_iff,k,Nat.zero_lt_of_lt k]
  obtain ⟨a,b⟩ := Delay.excludes _ _ _ p
  exact ⟨b (by simp [Delay.openAt,slot,k]),a,(forDebtor x g).1⟩

def check (x : Inquiry) (d : Receiver.File) (t : Moment) (l : Loss) :=
  let k := d.issue
  if assess x==some true && k.id==x.stock.uid && k.unit==0 &&
      k.start==x.stock.time && (present x).all (fun e => e.uid != x.stock.uid) then
    Receiver.decision d (slot x) t l
  else none

def FileReady (x : Inquiry) (d : Receiver.File) :=
  checked x=true ∧ Ground x ∧ x.b.units≤x.stock.what.packed ∧
  x.b.units≤x.stock.what.vehicle ∧ destination x=false ∧
  d.issue.id=x.stock.uid ∧ d.issue.unit=0 ∧ d.issue.start=x.stock.time ∧
  ∀ e∈present x,e.uid≠x.stock.uid

theorem granted (x d t l p v b) : check x d t l=some (p,v,some b) ↔
    FileReady x d ∧ Receiver.Linked d (slot x) t ∧ p=x.b.creditor ∧ v=.yes ∧
    Receiver.state d t=.yes ∧ Interest (reverse x.b x.stock.time) t l ∧
    l.id≠x.b.key ∧ newDuty (reverse x.b x.stock.time) l=b := by
  unfold check
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne,prepared,and_assoc] at h
    rw [Receiver.loss]
    have u : FileReady x d := h
    simp [u,show d.issue.start=x.stock.time from u.2.2.2.2.2.2.2.1,slot]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne,prepared,and_assoc] at h
    exact ⟨fun a => by contradiction,fun a => (h a.1).elim⟩

theorem roles {x d t l p v b} (h : check x d t l=some (p,v,some b)) :
    p=x.b.creditor ∧ b.debtor=x.b.creditor ∧ b.creditor=x.b.debtor ∧
    b.key≠x.b.key ∧ b.units=l.units ∧ b.source=x.b.key ∧
    x.b.units≤x.stock.what.packed ∧ x.b.units≤x.stock.what.vehicle ∧
    ∀ n, n<x.b.units → Delay.lateDebt (slot x) n x.stock.time=false := by
  obtain ⟨u,_,j,_,_,_,k,rfl⟩ := (granted ..).mp h
  obtain ⟨a,o,r,s,w,_⟩ := u
  have g := (prepared ..).mpr ⟨a,o,r,s,w⟩
  exact ⟨j,rfl,rfl,k,rfl,rfl,r,s,fun n m => (held x g n m).2.1⟩

end Dogma.Redress.Cooperate.Shipment.Cost
