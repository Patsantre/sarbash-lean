import Dogma.OffsetAddressed
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.LocalKey.Either
open Personal.Stop
def Eligible (a b : Claim) (s k t : Moment) (n : Nat) :=
  a.b.debtor=b.b.creditor ∧ a.b.creditor=b.b.debtor ∧
  a.b.creditor≠b.b.creditor ∧ (a.b.deal,a.b.key)≠(b.b.deal,b.b.key) ∧
  a.b.object=b.b.object ∧
  ((∃ c, a.b.object=.money c) ∨ (∃ i, a.b.object=.thing i) ∧ a.fungible=true ∧ b.fungible=true) ∧
  Ordinary.ordinary a k ∧ Ordinary.ordinary b k ∧ s.through k=true ∧ k.through t=true ∧ 0<n

theorem mirror (a b s k t n) (h : Eligible a b s k t n) : Eligible b a s k t n := by
  obtain ⟨d,c,m,l,u,g,p,q,w⟩ := h
  exact ⟨c.symm,d.symm,Ne.symm m,Ne.symm l,u.symm,
    by rw [←u];exact g.imp_right (fun z => ⟨z.1,z.2.2,z.2.1⟩),q,p,w⟩

def file (a b : Claim) (s k : Moment) (id n : Nat) : Hearing.File :=
  {d:=Ordinary.file a b s k id n .creditor,bornPassive:=s,bornActive:=s}
def ordinaryLaw : Hearing.Policy := {view:={},mature:=.symmetric}

theorem settled (v f t) (yes : f.availableRight=Evidence.yes) :
    Hearing.verdict v (coded f) t=.yes ↔ Admission v f t true := by
  rw [←admissible,Hearing.verdict]
  have h : (coded f).availableRight.options=[true] := by rw [show (coded f).availableRight=Evidence.yes from yes];rfl
  rw [h]
  cases g : Hearing.threshold v (coded f) t true <;> simp [Evidence.conclude,List.any,g]

def settle (a b : Claim) (s k t : Moment) (id n : Nat) :=
  run ordinaryLaw (file a b s k id n) (some a.b.deal) t

theorem own (a b s k t id n z)
    (move : (sheet (file a b s k id n).d).start≠z) :
    settle a b s k t id n=.ok (some z) ↔
      Eligible a b s k t n ∧ Consumed (sheet (file a b s k id n).d).start z n := by
  unfold settle
  rw [posted _ _ _ _ _ move,settled ordinaryLaw (file a b s k id n) t rfl,←and_assoc]
  refine and_congr_left' ?_
  simp only [Identifies,labels,file,Ordinary.file,Ordinary.paper,Eligible,Admission,
    Tied,Direction,ordinaryLaw,Hearing.adjusted,Hearing.point,operative,Clear,Ordinary.ordinary]
  simp [-Prod.mk.injEq]
  constructor
  · rintro ⟨l,⟨m,_,u,v,p⟩,⟨d,c⟩,e,g,x,y,_,w,z,i,j,o,r⟩
    exact ⟨d,c,m,Ne.symm l,e,g,⟨v,w,i,o⟩,⟨u,z,j,r⟩,x,y,p⟩
  · rintro ⟨d,c,m,l,e,g,⟨v,w,i,o⟩,⟨u,z,j,r⟩,x,y,p⟩
    exact ⟨Ne.symm l,⟨m,c ▸ m,u,v,p⟩,⟨d,c⟩,e,g,x,y,x,w,z,i,j,o,r⟩
def debit (a b : Claim) (q : Nat) : Bal :=
  ⟨b.b.units-q,a.b.units-q,0,q⟩
theorem amount (a b s k t id n q) (positive : 0<q) :
    settle a b s k t id n=.ok (some (debit a b q)) ↔
      Eligible a b s k t n ∧ q=min (min a.b.units b.b.units) n := by
  rw [own a b s k t id n (debit a b q) (fun h =>
    Nat.ne_of_gt positive (congrArg Bal.net h.symm))]
  refine and_congr_right' ?_
  change (∃ u : Nat, 0<u ∧ u≤n ∧ b.b.units-q+u=b.b.units ∧ a.b.units-q+u=a.b.units ∧
    (0:Nat)=0 ∧ q=0+u ∧ (u=n ∨ b.b.units-q=0 ∨ a.b.units-q=0)) ↔ _
  constructor
  · rintro ⟨u,_,_,_,_,_,_,_⟩;omega
  intro e
  exact ⟨q,by omega⟩

theorem both (a b s k t id n q) (positive : 0<q) :
    (settle a b s k t id n=.ok (some (debit a b q)) ∧
     settle b a s k t id n=.ok (some (debit b a q))) ↔
      Eligible a b s k t n ∧ q=min (min a.b.units b.b.units) n := by
  rw [amount _ _ _ _ _ _ _ _ positive,amount _ _ _ _ _ _ _ _ positive]
  exact ⟨And.left,fun h => ⟨h,mirror _ _ _ _ _ _ h.1,by rw [Nat.min_comm b.b.units];exact h.2⟩⟩

theorem exhausted (a b s k t id n q) (positive : 0<q)
    (ok : settle a b s k t id n=.ok (some (debit a b q)))
    (all : min a.b.units b.b.units ≤ n) :
    (debit a b q).left=0 ∨ (debit a b q).counter=0 := by
  have k := ((amount _ _ _ _ _ _ _ _ positive).mp ok).2
  simp [debit];omega
end Dogma.Offset.LocalKey.Either
