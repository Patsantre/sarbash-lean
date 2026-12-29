import Dogma.PolicyLiability
set_option autoImplicit false
namespace Dogma.Cession.Policy.Liability




def partAt (f : Claim) (x : Tranche) (n : Nat) :=
  Cession.splitAt (reduced f n) (eventAt f x n).move (min n x.receipt.what.units)

theorem change_part {d f x t n}
    (h : Connected d f) (w : Received f x) (v : x.known.through t=true) (p : 0<n) :
    change (reduced f n) (eventAt f x n) t true=some (partAt f x n) := by
  obtain ⟨_,_,_,_,_,_,_,ld,vc,ins,vk,_,u,b,c,k,a,cash,_,object⟩ := h
  obtain ⟨ev,⟨_,_,⟨payer,toPerson,_,coin,_⟩,pos⟩,_,date⟩ := w
  have atT : x.receipt.time.through t=true := by
    simp only [Moment.through_iff] at date v ⊢; omega
  have distinct1 : f.right.b.creditor≠f.insurer := vc ▸ b
  have distinct2 : f.right.b.debtor≠f.insurer := ld ▸ c
  have distinct3 : f.right.b.creditor≠f.right.b.debtor := by rw [←vc,←ld];exact u
  have transfer : Matches (reduced f n) (eventAt f x n).move :=
    ⟨rfl,rfl,rfl,rfl,distinct1,distinct2,distinct3⟩
  have amount : 0 < min n x.receipt.what.units := by omega
  apply (change_iff ..).mpr
  refine ⟨⟨x.known,rfl,date,v⟩,atT,transfer,p,k,?_,amount,rfl,?_
    ⟩
  · exact ⟨⟨ev,ld⟩,⟨rfl,rfl,rfl,rfl,(ins.trans payer).symm,
      (vk.trans toPerson).symm.trans vc,(object.trans coin).symm,pos,Nat.le_refl _⟩,
        a,cash,rfl,rfl,rfl⟩
  · exact (split_iff ..).mp rfl

theorem exact_part {d f x t n z}
    (h : Connected d f) (w : Received f x) (v : x.known.through t=true) :
    change (reduced f n) (eventAt f x n) t true=some z ↔
      0<n ∧ z=partAt f x n := by
  by_cases p : 0<n
  · rw [change_part h w v p]; simp [p,eq_comm]
  · exact iff_of_false (fun a => p ((change_iff ..).mp a).2.2.2.1) (fun a => p a.1)

theorem fields (f x n) :
    let s := partAt f x n
    s.acquired.b.units=min n x.receipt.what.units ∧ s.prior.b.units=n-x.receipt.what.units ∧
    s.acquired.b.creditor=f.insurer ∧ s.acquired.b.debtor=f.right.b.debtor ∧
    s.acquired.b.basis=f.right.b.basis ∧ s.acquired.b.source=f.right.b.source ∧
    s.acquired.b.key=f.right.b.key ∧ s.acquired.terms=f.right.terms ∧
    s.prior.b.creditor=f.right.b.creditor ∧ s.source=x.uid ∧ s.atDate=x.receipt.time := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change n-min n x.receipt.what.units = n-x.receipt.what.units
  omega



theorem former {d f x t n z} (h : Connected d f) (w : Received f x)
    (v : x.known.through t=true) (u : x.uid≠x.receipt.uid)
    (k : n≤f.right.b.units) (l : x.receipt.what.units≤f.duty.units)
    (a : f.applicable=.yes) (b : f.right.b.basis=.injury) :
    step f x t n=some z ↔ 0<n ∧ z=partAt f x n := by
  have s : same f x=true := by
    obtain ⟨_,_,_,_,risk,co,ag,ld,vc,ins,vk,key,_⟩ := h
    exact (facts ..).mpr ⟨risk b,b,ag,co,w.1,a,ld,vc,ins,vk,key,w.2.1,u,w.2.2.1⟩
  rw [←exact_part h w v,step_iff,change_iff]
  simp [s,k,l]

theorem distinct_ground {f x t n z} (h : f.right.b.basis≠.injury) :
    step f x t n≠some z := by
  intro a
  exact h ((facts ..).mp ((step_iff ..).mp a).1).2.1

end Dogma.Cession.Policy.Liability
