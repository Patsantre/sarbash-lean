import Dogma.TeamAllocationLink


set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Allocation

theorem zeroUnless (zs p) (h : p ∉ List.map Part.who zs) : towards p zs=0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map,List.mem_cons,not_or] at h
    have a := ih h.2
    simp [towards] at *
    simp [sum,Ne.symm h.1,a]

theorem exactly (xs : List Part) (q : EventKeys.Unique (xs.map Part.who)) :
    ∀ z ∈ xs, towards z.who xs=z.face := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases q with
    | add k rest =>
      intro z member
      have step : towards z.who (y::ys) =
          (if y.who==z.who then y.face else 0)+towards z.who ys := rfl
      rw [step]
      rcases List.mem_cons.mp member with rfl | g
      · simp [zeroUnless _ _ k]
      · have ne : y.who≠z.who := fun w => k (List.mem_map.mpr ⟨_,g,w.symm⟩)
        simp [ne,ih rest z g]

theorem oneReceipt {v s u t ask ts force b e}
    (a : Edition.Current v s u force) (j : read v=some .all)
    (f : Fair v s u t .all ts) (one : receipts ts t=[e])
    (fullPayment : e.what.delivery.units=v.header.debt.units)
    (table : rows b e=v.parts)
    (nonempty : ask≠[]) (names : ∀ i ∈ ask, i ∈ v.header.debt.debtor::v.header.members) :
    run v s u t ask ts force b=some 0 := by
  obtain ⟨m,p,k,g,_⟩ := (united_iff ..).mp a.1
  have q : EventKeys.Unique (v.parts.map Part.who) := by
    rw [m]; have good := g.2.1
    cases good with | add _ tail => cases tail;assumption
  have l (z) (x : z ∈ v.parts) : amount b ts t z.who=z.face := by
    simp only [amount,one,paidOn,table,Nat.add_zero,exactly v.parts q z x]
  apply (result ..).mpr
  refine ⟨.all,⟨a.1,j,nonempty,names,fun z x => Nat.le_of_eq (l z x)⟩,⟨a,f,?_⟩,?_⟩
  · have mem : e ∈ receipts ts t := by rw [one];simp
    obtain ⟨g₀,b₀⟩ := List.mem_filter.mp mem
    obtain ⟨p₀,t₀⟩ := List.mem_filter.mp g₀
    obtain ⟨_,_,_,_,_,_,_,w,i,iw,_⟩ := f.2.2.2.2 e p₀ t₀ b₀
    rw [one];simp
    rw [Correct,table]
    refine ⟨List.mem_map.mpr ⟨w,i,iw⟩,q,k.trans fullPayment.symm,?_⟩
    intro z h
    exact ⟨p _ h,z,h,rfl,(access_iff ..).mpr ⟨e.what.delivery.giver,by simp,.inr (.inl rfl)⟩⟩
  · rw [full _ _ _ _ _ (.inl ⟨rfl,nonempty⟩)]
    suffices aux : ∀ xs : List Part, (∀ z ∈ xs, amount b ts t z.who=z.face) →
        0=sum (fun z => z.face-amount b ts t z.who) xs from aux _ l
    intro xs k
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at k
      simp [sum,k.1,←ih k.2]
end Dogma.Personal.Team.Book.Account.Allocation
