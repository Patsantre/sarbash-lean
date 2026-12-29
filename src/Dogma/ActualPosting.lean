import Dogma.EarlyDuty
import Dogma.DebtorChoice





set_option autoImplicit false
namespace Dogma.Destination.Early.Post

theorem single (p : Payment) (x : Entry) (ok : 0<x.bond.units) :
    settle p (.target .appointed [x])=
      .recorded .appointed [⟨x,min p.units x.bond.units⟩] (p.units-x.bond.units) := by
  apply (settle_iff ..).mpr
  refine ⟨[x],rfl,?_,?_⟩
  · simp only [Proper,principal,Nat.add_zero]
    exact ⟨ok,Nat.min_le_right ..,.cons rfl .nil⟩
  simp only [spent,Nat.add_zero]
  omega

theorem namedAmount {r p es m d fs ys}
    (ok : first r p es m d fs=.target .appointed ys) :
    ∃ x ∈ es, x.bond.key=m.forKey ∧ ys=[x] ∧
      settle p (first r p es m d fs)=
      .recorded .appointed [⟨x,min p.units x.bond.units⟩] (p.units-x.bond.units) := by
  obtain ⟨_,pool,_,_,_,⟨f,s,k⟩,v,z⟩ := (credited ..).mp ok
  obtain ⟨x,o,key⟩ := (v f s k).1.2.2.2.2.1
  have eq : ys=[x] := by rw [z,key,namesOne es x pool.2.2.1 o]
  exact ⟨x,o,key.symm,eq,by rw [ok,eq]; exact single _ _ (pool.2.2.2 x o).2.1⟩

structure Record where
  credit : Payment
  byCreditor : Person
  heardAt : Moment
  postedAt : Moment
  against : Key
  amount : Nat
  deriving Repr, DecidableEq

def valid (p : Payment) (es : List Entry) (m : Message) (a : Record) :=
  p == a.credit && a.byCreditor == p.payee && a.amount == p.units &&
    m.payment == p.id && m.byWhom == p.payer && m.toWhom == p.payee &&
    m.mode != .unexpressed && m.sent.through a.heardAt &&
    a.heardAt.through a.postedAt && p.whenPaid.through a.postedAt &&
    enoughToAsk p es && es.any (fun x => x.bond.key==a.against && decide (p.units≤x.bond.units)) &&
    es.any (fun x => x.bond.key==m.forKey && decide (p.units≤x.bond.units))



def witness (m : Message) (a : Record) (kept soon : Bool) (ds : List Description) : File :=
  ⟨⟨kept,soon,true,a.against==m.forKey⟩,ds⟩

def certain (m : Message) (k : Knowledge) : Message :=
  {m with persisted:=if k.persisted then .yes else .no,
          prompt:=if k.prompt then .yes else .no,
          heard:=if k.heard then .yes else .no,
          followed:=if k.followed then .yes else .no}

def inspect (p : Payment) (es : List Entry) (m : Message) (a : Record)
    (kept soon : Bool) (ds : List Description) : Option Evidence :=
  let f := witness m a kept soon ds
  if valid p es m a && decide (f.heard ∈ completions m) then
    violation p es (certain m f.heard) usual [f]
  else none

theorem linked {p es m a kept soon ds}
    (h : inspect p es m a kept soon ds=some .yes) :
    let f := witness m a kept soon ds
    valid p es m a=true ∧ Possible m f.heard ∧ a.against≠m.forKey ∧
    identifiable m es ds=true ∧
    first {view:=explanation} p es (certain m f.heard) usual [f]=
      .target .appointed (directGroup es m.forKey) := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,completions_iff] at h
  split at h
  · rename_i g
    obtain ⟨_,_,_,_,_,⟨w,mw,c⟩,all⟩ := (established ..).mp h
    have y : w=witness m a kept soon ds := by simpa using mw
    subst w
    obtain ⟨_,a1,a2⟩ := all _ mw c
    have z := sameDirection _ _ _ _ _ {view:=explanation} rfl h
    simp only [Bool.and_eq_true,decide_eq_true_eq,completions_iff] at g
    refine ⟨g.1,g.2,?_,a1,z.1⟩
    simpa [witness] using a2
  · contradiction

theorem clock {p es m a} (ok : valid p es m a=true) :
    a.credit=p ∧ a.byCreditor=p.payee ∧ a.amount=p.units ∧
    m.sent.through a.heardAt=true ∧ a.heardAt.through a.postedAt=true ∧
    p.whenPaid.through a.postedAt=true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨q,x,y,_,_,_,_,r,s,t,_⟩ := ok
  exact ⟨q.symm,x,y,r,s,t⟩

end Dogma.Destination.Early.Post
