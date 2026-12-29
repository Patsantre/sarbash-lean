import Dogma.AgencyRights
import Dogma.AgencyBook



set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Dogma.Agency.Other.Settled
open Replacement Competition.Selected Ledger

def leg (q : File) (ys : List Pay) : Leg := ⟨q.f.t.frame.asDebtor,ys⟩

def observed (f : Recipient.File) (q : File) (ys : List Pay) :=
  f.bond==q.f.bond && q.f.bond.creditor != q.f.bond.debtor &&
    q.f.act.what.giver != q.f.act.what.recipient && q.f.t.frame.remote &&
    q.f.t.frame.intact && q.f.received && decide (q.f.act.what.units≤q.f.bond.units) &&
    sound f (leg q ys) &&
    ys.all (fun y => (Actor.opened q.f.t.frame).all (fun x => x.uid != y.uid))

def Paid (f : Recipient.File) (q : File) (ys : List Pay) :=
  f.bond=q.f.bond ∧ q.f.bond.creditor≠q.f.bond.debtor ∧
    q.f.act.what.giver≠q.f.act.what.recipient ∧ Actor.Outsider q.f.t.frame ∧
    q.f.t.frame.intact=true ∧ q.f.received=true ∧ q.f.act.what.units≤q.f.bond.units ∧
    Chain f (leg q ys) ∧ ∀ y∈ys,∀ x∈Actor.opened q.f.t.frame,x.uid≠y.uid

theorem observed_iff (f q ys) : observed f q ys=true ↔ Paid f q ys := by
  simp [observed,Paid,Actor.remote_iff,sound_iff,List.all_eq_true,and_assoc]

def portion (q : File) (n : Nat) : File :=
  let r := q.f.t.frame
  fixed {q with f:={q.f with t:={q.f.t with frame:={r with
    proposal:={r.proposal with what:={r.proposal.what with units:=n}}}}}}

def amount (v f q ys t) := value v f (leg q ys) t

def read (v f q ys t) :=
  if observed f q ys then some (portion q (amount v f q ys t)) else none

def claim (v f q ys t) := (read v f q ys t).bind token
def allocate (v f q ys t i) := ((read v f q ys t).map (inventory · i)).getD []

theorem provided (v f q ys t u) : read v f q ys t=some u ↔
    Paid f q ys ∧ portion q (amount v f q ys t)=u := by
  simp [read,observed_iff]

theorem actual (v f q ys t p) : claim v f q ys t=some p ↔
    Paid f q ys ∧
    ∃ n, Benefit.linked q.meaning q.transition (portion q (amount v f q ys t)).f=some (.entitled n) ∧
      Follows q.limit q.f.bond n ∧ q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true ∧
      Content (portion q (amount v f q ys t)).f q.limit q.terms n p := by
  cases h : observed f q ys <;> simp [claim,read,←observed_iff,h,token,Benefit.authorized]
  rfl

theorem creditedAmount (v f q ys t p) (h : claim v f q ys t=some p) :
    q.f.received=true ∧
    Recipient.routed v f q.f.t.frame.asDebtor ys t=
      some (settle q.f.bond.units (amount v f q ys t)) ∧
    p.predecessor=q.f.bond.creditor ∧ p.remaining+amount v f q ys t=q.f.bond.units ∧
    p.acquired.debtor=q.f.bond.debtor ∧ p.acquired.creditor=q.f.person ∧
    p.acquired.key=q.f.bond.key ∧ 0<p.acquired.units ∧
    p.acquired.units≤amount v f q ys t ∧ amount v f q ys t≤q.f.act.what.units ∧
    (q.transition=.explanation → p.acquired.units=amount v f q ys t) := by
  obtain ⟨k,n,e,_,_,_,c,u,o,_⟩ := (actual ..).mp h
  have x := (Benefit.right_iff ..).mp e
  have r := x.2.2.1
  have a : (portion q (amount v f q ys t)).f.paid=amount v f q ys t := by
    rw [Facts.paid,if_pos ((Foreign.receipt_iff ..).mpr r)]
    rfl
  have b := within ((primary ..).mpr x.2)
  have z := circuit v f _ t k.2.2.2.2.2.2.2.1
  have g := z.1
  rw [k.1] at g
  rw [a] at u b
  rw [o]
  refine ⟨k.2.2.2.2.2.1,g,c,u,rfl,rfl,rfl,b.1,b.2.1,z.2,?_⟩
  intro y
  change n=amount v f q ys t
  rcases x.2.2.2 with ⟨s,_⟩|⟨_,_,⟨_,w⟩|⟨s,_⟩⟩
  · simp [y] at s
  · exact w.trans a
  · simp [y] at s

theorem simultaneous (v f q ys t i b) (h : b∈allocate v f q ys t i) :
    ∃ p,claim v f q ys t=some p ∧
       b.security.old+b.money.old+b.shortfall.original=p.remaining ∧
       b.security.fresh+b.money.fresh+b.shortfall.successor=p.acquired.units ∧
       p.remaining+p.acquired.units≤q.f.bond.units := by
  cases z : read v f q ys t with
  | none => simp [allocate,z] at h
  | some u =>
    simp only [allocate,z,Option.map,Option.getD] at h
    obtain ⟨_,_,_,_,p,_,w,r⟩ := (deposited ..).mp h
    obtain ⟨m,d,_⟩ := Competition.stock ((Competition.both_iff ..).mpr r)
    obtain ⟨_,rfl⟩ := (provided ..).mp z
    exact ⟨p,by simpa [claim,z] using w,m,d,(Benefit.extent _ _ _ _ _ _ w).1⟩

theorem original (v f q ys t) (a : Linked f q.f.t) (d : Paid f q ys)
    (past : q.f.act.time.through t=true) : claim v f q ys t=right f q := by
  have c := receivedAt v _ _ (receipt f q.f.t a)
  have e : amount v f q ys t=q.f.act.what.units := by
    change (leg q ys).first.time.through t=true at past
    change Recipient.atSource v f (leg q ys).first=true at c
    simp only [amount,value,past,c,if_true]
    rfl
  simp only [claim,read,(observed_iff ..).mpr d,e,if_true,Option.bind,
    right,examine,(gate_iff ..).mpr a,inspect]
  rfl
end Dogma.Agency.Other.Settled
