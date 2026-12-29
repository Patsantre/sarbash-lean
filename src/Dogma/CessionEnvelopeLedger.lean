import Dogma.CessionEnvelopeDecision
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Bank.Remainder.Routes
open Mail

theorem component (f q r u v) (h : Ready f) (k : enter f q=some r) :
    allocation f q u v=true ↔ Allowed f r q u v := by
  simp [allocation_iff,Possible,k,h]

theorem single (f q r d) (h : Ready f) (k : enter f q=some r) :
    common f q=some d ↔ ∀ u v, Allowed f r q u v → after f v=d := by
  simp [common,(review_iff ..).mpr ⟨k,h⟩,consensus_iff]

theorem law (f q u v) (a : allocation f q u v=true) :
    u≤f.rights.r.b.units-f.rights.bargain.quantity ∧ v≤f.rights.bargain.quantity ∧
    u+v≤f.payment.amount ∧
    f.rights.r.b.units-f.rights.bargain.quantity-u+(f.rights.bargain.quantity-v)+u+v =
      f.rights.r.b.units ∧
    u+v+(f.payment.amount-(u+v))=f.payment.amount ∧
    ∃ p, owner f.rights f.payment.number=some p ∧
      (p=f.rights.m.next ∨ p=f.rights.m.old) := by
  obtain ⟨_,r,e,k,_,i⟩ := (allocation_iff ..).mp a
  obtain ⟨w,o,_⟩ := (enter_iff ..).mp e
  obtain ⟨j,g,_⟩ := parts _ _ _ w
  have u0 : u≤r.share.prior.b.units ∧ v≤r.share.acquired.b.units ∧ u+v≤f.payment.amount := by
    obtain ⟨l,m,n,_⟩ := i
    cases q
    · simp only [caps] at l m
      unfold discharge at m
      split at m <;> simp only [ledger] at * <;> omega
    · by_cases h : f.payment.number=f.rights.current <;>
        cases t : seen k f.payment.booked f.rights.m <;>
        simp [caps,h,t] at l m <;> omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,r.who,o,?_⟩
  rcases (account _ _ _ ((place_iff ..).mp w).2.2.1).mp o with k|k
  · exact .inr k.2
  exact .inl k.2

theorem steadyNamed (f r) (e : enter f .named=some r)
    (g : unresolved f.box f.payment.booked [f.rights.m]
      (f.payment.number==f.rights.current)=false)
    (k) (ok : Permitted f.box k f.payment.booked) :
    bounds f r .named k=bounds f r .named f.box := by
  obtain ⟨j,own,_⟩ := (enter_iff ..).mp e
  by_cases p : f.payment.number=f.rights.current
  · have u : r.who=r.share.acquired.b.creditor := by
      have y := ((place_iff ..).mp j).2.2.1
      rw [p,owner,if_neg (Ne.symm y),if_pos rfl] at own
      exact (Option.some.inj own).symm.trans (parts _ _ _ j).2.2.1.symm
    simp only [bounds,caps,discharge,addressee,ledger,wire,u,beq_self_eq_true,Bool.true_or]
  have d : unresolved f.box f.payment.booked [f.rights.m] false=false := by
    rw [show (f.payment.number==f.rights.current)=false from
      Bool.eq_false_iff.mpr fun e => p (eq_of_beq e)] at g
    exact g
  have a := fixedTarget _ _ _ _ f.rights.m.old ok d
  simp only [bounds,caps,discharge,addressee,ledger,wire,a]

theorem oldNamed (f z) (h : Ready f) (y : showAt f .specified=some z) :
    (∀ u v, allocation f .named u v=true ↔ u=0 ∧ v=z.newPaid) ∧
    common f .named=some z.asOfNow := by
  obtain ⟨_,_,_,_,_,paid,_,_,state⟩ := accounted _ _ _ y
  have same : after f z.newPaid=z.asOfNow := by
    rw [state,after,show f.rights.bargain.quantity-z.newPaid=z.assigned by omega]
  obtain ⟨j,t,c,i,rfl⟩ := (show_iff ..).mp y
  obtain ⟨s,e,w,g,rfl⟩ := (examine_iff ..).mp c
  obtain ⟨l,p,a,rfl⟩ := (credited_iff ..).mp g
  let r := Ticket.mk s p
  have n : enter f .named=some r := (enter_iff ..).mpr ⟨w,a,l⟩
  simp only [report] at i
  split at i
  · contradiction
  rename_i i0
  have clean : unresolved f.box f.payment.booked [f.rights.m]
      (f.payment.number==f.rights.current)=false := Bool.eq_false_iff.mpr i0
  cases Option.some.inj i
  have ans (u v) : Allowed f r .named u v ↔
      u=0 ∧ v=(entry f.box (ledger f.rights r.share) (wire f r.who)).credited := by
    rw [←namedCaps]
    constructor
    · rintro ⟨k,m,ok⟩
      rw [←steadyNamed f r n clean k m]
      exact (Whole.exact ..).mpr ok
    intro j
    refine ⟨_,trialAllowed _ _ none,(Whole.exact ..).mp ?_⟩
    rw [show Whole.range (caps f r (sample f.box f.payment.booked none) .named)
          f.payment.amount = bounds f r .named f.box from
            steadyNamed f r n clean _ (trialAllowed _ _ none)]
    exact j
  refine ⟨fun u v => (component _ _ _ _ _ h n).trans (ans u v),?_⟩
  apply (single _ _ _ _ h n).mpr
  intro u v m
  rw [((ans ..).mp m).2]
  exact same

theorem earlierKnown (b t m) (a : Whole.earlier b t m=true) : priorDelivery b t m=true := by
  obtain ⟨x,g,y,d,i,p⟩ := (Whole.earlier_iff ..).mp a
  refine List.any_eq_true.mpr ⟨x,g,(Bool.and_eq_true ..).mpr
    ⟨(effective_iff ..).mpr y,?_⟩⟩
  rw [bne_iff_ne,i]
  intro e
  cases Option.some.inj e
  simp [Moment.earlier] at p

theorem steadyWhole (f r k) (t : Permitted f.box k f.payment.booked)
    (z : Whole.Range) (a :
    (Whole.rooms (Whole.mode f.rights f.payment f.box) r.share.prior.b.units
      r.share.acquired.b.units).map (fun w => Whole.range w f.payment.amount) = some z) :
    bounds f r .whole k=z := by
  unfold Whole.mode at a
  split at a
  · contradiction
  split at a
  · rename_i h; simpa [bounds,caps,h,Whole.rooms] using a
  rename_i h
  split at a
  · rename_i g
    have seenNow := (t _).1 (earlierKnown _ _ _ g)
    simpa [bounds,caps,h,seenNow,Whole.rooms] using a
  rename_i g
  split at a
  · contradiction
  rename_i j
  have no : seen k f.payment.booked f.rights.m=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have d : priorDelivery f.box f.payment.booked f.rights.m=false := by
      apply Bool.eq_false_iff.mpr
      intro i
      obtain ⟨l,lm,p⟩ := List.any_eq_true.mp i
      obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp p
      obtain ⟨d,n,_,w⟩ := ((effective_iff ..).mp u).2
      have neq : d≠f.payment.booked := by simpa [n] using v
      exact g ((Whole.earlier_iff ..).mpr
        ⟨l,lm,(effective_iff ..).mp u,d,n,by simpa [Moment.through,neq] using w⟩)
    exact j (firstOnly _ _ _ (by simp [undecided,d,(t _).2 e]))
  simpa [bounds,caps,h,no,Whole.rooms] using a

theorem oldWhole (f z w) (h : Ready f) (e : entire f=some z) (a : z.options=some w)
    (u v) : allocation f .whole u v=true ↔ ∃ y, showAt f (.general u v)=some y := by
  rw [alternatives f z w u v e a]
  obtain ⟨s,p,m,n,k,rfl⟩ := (Whole.review_iff ..).mp e
  let r := Ticket.mk s p
  have t : enter f .whole=some r := (enter_iff ..).mpr ⟨m,k,n⟩
  rw [component _ _ _ _ _ h t]
  constructor
  · rintro ⟨b,o,d⟩
    rw [←steadyWhole f r b o w a]
    exact (Whole.exact ..).mpr d
  intro v
  refine ⟨_,trialAllowed _ _ none,(Whole.exact ..).mp ?_⟩
  change Whole.represents (bounds f r .whole (sample _ _ none)) _ _
  rw [steadyWhole f r _ (trialAllowed _ _ none) w a]
  exact v

end Dogma.Cession.Bank.Remainder.Routes
