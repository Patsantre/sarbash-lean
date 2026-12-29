import Dogma.PackageCourtProof





set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Dogma.Exchange.Batch.Whole

def lots (o : Order) (xs : Entries) (t : Moment) :=
  (o.supply.separable && !o.supply.together) ||
    (seen xs t).all (fun m => o.cash.direct m || m.what.units==o.lot.units)
def within (o : Order) (xs : Entries) (t : Moment) (x : Claim) :=
  let b := sued o x.side
  divisible o || (lots o xs t &&
    (x.amount==b.units || volume b t xs+x.amount==b.units))
def Covered (o : Order) (xs : Entries) (t : Moment) (x : Claim) :=
  let b := sued o x.side
  (o.supply.separable=true ∧ o.supply.together=false ∧ o.divisiblePrice=true) ∨
   (((o.supply.separable=true ∧ o.supply.together=false) ∨
     ∀ m ∈ xs,m.time.through t=true → o.cash.direct m=false → m.what.units=o.lot.units) ∧
   (x.amount=b.units ∨ volume b t xs+x.amount=b.units))
theorem within_iff (o xs t x) : within o xs t x=true ↔ Covered o xs t x := by
  have imp (a b : Bool) : (a || b)=true ↔ (a=false → b=true) := by cases a <;> simp
  have ax (e) : (o.cash.direct e || (e.what.units==o.lot.units))=true ↔
      (o.cash.direct e=false → e.what.units=o.lot.units) := by rw [imp,beq_iff_eq]
  simp only [within,lots,divisible,Covered,seen,List.all_eq_true,List.mem_filter,
    and_imp,ax,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

theorem broader (o xs t x) (h : coveredClaim o xs t x=true) : within o xs t x=true := by
  rw [within_iff]
  rcases (claim_iff ..).mp h with a|⟨q,u⟩
  · exact Or.inl a
  refine Or.inr ⟨Or.inr ?_,Or.inl q⟩
  intro m mem z cash
  simpa [cash] using u m mem z

def sue (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) (h : Option Hold) := do
  if !EventKeys.distinct (trialKeys xs e h t) || !within o xs t x then none else
  let z ← totals o xs t
  let n ← reserved o xs t x.side h
  some (decideClaim v o r xs z t e x n)

theorem sue_iff (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) (h : Option Hold) :
    sue v o r xs t e x h = some .pass ↔
    EventKeys.Unique (trialKeys xs e h t) ∧ within o xs t x = true ∧
    ∃ z : Totals, (Compatible o xs t ∧ Received o.lot t xs z.taken ∧ Received o.cash t xs z.paid) ∧
    ∃ n, reserved o xs t x.side h = some n ∧ Passes v o r xs z t e x n := by
  rw [← EventKeys.distinct_iff]
  cases g : EventKeys.distinct (trialKeys xs e h t) <;> cases r₀ : within o xs t x <;>
    simp [sue,g,r₀,bind,Option.bind_eq_some,totals_iff,pass_iff]

theorem retain (v o r xs t e x h) (k : coveredClaim o xs t x=true) :
    sue v o r xs t e x h=Batch.sue v o r xs t e x h := by
  simp only [sue,Batch.sue,k,broader _ _ _ _ k]

open Package ExchangeTime.Ratio
def court (v : Barrier) (c : Contract) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) :=
  if !EventKeys.distinct (trialKeys xs e none t) || !within (details c) xs t x then none
  else (read c xs t).map fun z => outcome v c r xs z t e x

theorem court_iff (v c r xs t e x) :
    court v c r xs t e x=some .pass ↔
    EventKeys.Unique (trialKeys xs e none t) ∧ within (details c) xs t x=true ∧
    ∃ z, Journal c xs t z ∧ Allowed v c r xs z t e x := by
  simp only [←EventKeys.distinct_iff,←read_iff]
  unfold court
  cases q : read c xs t with
  | none => simp
  | some z =>
    cases EventKeys.distinct (trialKeys xs e none t) <;> cases within (details c) xs t x <;>
      simp [outcome_iff _ _ _ _ _ _ _ _ ((read_iff ..).mp q)]

theorem together (o : Order) (v r xs t e x) :
    court v (stated o) r xs t e x=sue v o r xs t e x none := by
  simp only [court,sue,back,oldRead]
  cases g : totals o xs t with
  | none => simp [bind,Option.bind]
  | some z =>
    have p := ((totals_iff ..).mp g).1.1
    simp [bind,Option.bind,reserved,oldOutcome _ p]

theorem seller (c xs t z n) (a : Journal c xs t z)
    (d : within (details c) xs t (priceClaim (details c) n)=true) :
    court .accepted c {} xs t {} (priceClaim (details c) n)=some .pass ↔
      0<n ∧ mature (details c) z t=true ∧ (z.paid+n)*scale c≤dueFor c z.taken := by
  have cash := (received_iff ..).mpr a.2.2.2.2.2.1
  have clean : EventKeys.Unique (trialKeys xs {} none t) := by
    have a' := Equivalent.addKeys a.2.1 [] .nil (by simp)
    simpa [trialKeys,EventKeys.opt,Option.filter] using a'
  have bound : (z.paid+n)*scale c≤dueFor c z.taken → z.paid+n≤(details c).cash.units :=
    fun h => (cancelScale _ _ _ (denominators a).1).mp (Nat.le_trans h (bounded a).1)
  rw [court_iff]
  simp only [←read_iff,(read_iff ..).mpr a,Option.some.injEq,exists_eq_left,
    d,clean,true_and]
  simp [Allowed,sued,priceClaim,cash,basedOnAcceptance,input,PairedRelief,Backed,Batch.author]
  exact fun _ _ => bound

theorem buyer (c xs t z n) (a : Journal c xs t z)
    (d : within (details c) xs t (goodsClaim (details c) n)=true) :
    court .accepted c {} xs t {} (goodsClaim (details c) n)=some .pass ↔
      0<n ∧ input (details c) .buyer z t=true ∧ (z.taken+n)*countBy c ≤ Package.bought c z.paid := by
  have goods := (received_iff ..).mpr a.2.2.2.2.1
  have clean : EventKeys.Unique (trialKeys xs {} none t) := by
    have a' := Equivalent.addKeys a.2.1 [] .nil (by simp)
    simpa [trialKeys,EventKeys.opt,Option.filter] using a'
  have bound : (z.taken+n)*countBy c≤Package.bought c z.paid → z.taken+n≤(details c).lot.units :=
    fun h => (cancelScale _ _ _ (denominators a).2).mp (Nat.le_trans h (bounded a).2.2)
  rw [court_iff]
  simp only [←read_iff,(read_iff ..).mpr a,Option.some.injEq,exists_eq_left,
    d,clean,true_and]
  simp [Allowed,sued,goodsClaim,goods,basedOnAcceptance,PairedRelief,Backed,Batch.author]
  exact fun _ _ => bound

end Dogma.Exchange.Batch.Whole
