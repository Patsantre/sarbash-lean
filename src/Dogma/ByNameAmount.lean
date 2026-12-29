import Dogma.ByNameTranches


set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Named
open Book Book.Account
variable {o : Opening} {c : File} {r : Rule} {ask : List Person} {n : Nat}
theorem Basis.roster (f : Basis o c r) :
    EventKeys.Unique c.v.header.members ∧ c.v.header.debt.debtor ∉ c.v.header.members := by
  have good := f.current.1.1.2.1
  cases good with
  | add d tail =>
    cases tail with
    | add _ rest => exact ⟨rest, fun h => d (List.mem_cons_of_mem _ h)⟩

theorem Basis.names (f : Basis o c r) :
    EventKeys.Unique (c.v.parts.map Part.who) ∧
    c.v.header.debt.debtor ∉ c.v.parts.map Part.who := by
  rcases f.layout.2.2.1 with ⟨_,e⟩|⟨distinct,eq⟩
  · rw [e]
    exact ⟨.nil,by simp⟩
  exact ⟨distinct,fun h => f.roster.2 ((eq _).mp h)⟩

theorem Basis.reconcile (f : Basis o c r) :
    sum (fun z => posted c z.who) (ledger c.v).parts = received c := by
  apply Allocation.receiptsEqual _ _ _ _ _ f.correct
  unfold ledger
  split
  · exact f.names.1
  · exact .add f.names.2 f.names.1

theorem Basis.face (f : Basis o c r) :
    sum Part.face (ledger c.v).parts = c.v.header.debt.units := by
  unfold ledger
  split
  · assumption
  · exact Nat.sub_add_cancel f.layout.2.1

theorem Basis.balance (f : Basis o c r) :
    sum (fun z => z.face - posted c z.who) (ledger c.v).parts + received c =
      c.v.header.debt.units := by
  rw [← f.reconcile, ← distribute, ← f.face]
  suffices aux : ∀ xs : List Part, (∀ z ∈ xs, posted c z.who ≤ z.face) →
      sum (fun z => z.face - posted c z.who + posted c z.who) xs = sum Part.face xs from
    aux _ f.bounded
  intro xs bound
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp bound
    rw [sum, sum, Nat.sub_add_cancel p, ih q]

theorem conserved (h : run o c ask = some n) : n + received c ≤ c.v.header.debt.units := by
  obtain ⟨r,f,_,rfl⟩ := (capacity_iff ..).mp h
  rw [← f.reconcile, ← f.face]
  exact covered _ _ _ _ _ f.bounded

theorem noReuse (h : run o c ask = some n) {x y : Line}
    (hx : x ∈ receipts c.lines c.stop) (hy : y ∈ receipts c.lines c.stop)
    (same : x.uid = y.uid) : x = y ∧ Allocation.rows c.sheet x = Allocation.rows c.sheet y := by
  obtain ⟨_,f,_⟩ := (capacity_iff ..).mp h
  have e := Trace.unique_id f.dated.2.2.2.1 (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 same
  exact ⟨e, congrArg _ e⟩

private theorem portions_ledger (v : Form) (pay : Person → Nat) (ps : List Person)
    (hd : v.header.debt.debtor ∉ ps) :
    portions pay ps (ledger v).parts = portions pay ps v.parts := by
  unfold ledger
  split
  · rfl
  · simp [portions, sum, hd]

private theorem eachAccess (d : Person) (ps : List Person) (hd : d ∉ ps) (z : Part) :
    access .each d ps z = true ↔ z.who ∈ ps := by
  rw [access_iff]
  constructor
  · rintro ⟨i, hi, rfl | g | ⟨_, rfl⟩ | g⟩
    · exact (hd hi).elim
    · cases g
    · exact hi
    · cases g
  · exact fun h => ⟨_,h,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩

private theorem sameAccess (d p : Person) (ps : List Person) (hd : d ∉ ps) (hne : ps ≠ [])
    (z : Part) : access (.overlap p) d ps z = true ↔ z.who ∈ [p] := by
  rw [access_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, rfl | g | ⟨g,_⟩ | g⟩
    · exact (hd hi).elim
    · cases g
    · cases g
    · exact (Rule.overlap.inj g).symm
  · intro e
    cases ps with
    | nil => contradiction
    | cons i is => exact ⟨i, by simp, .inr (.inr (.inr (congrArg _ e.symm)))⟩

theorem amount_iff (f : Basis o c r) (a : Eligible c.v ask) (n : Nat) :
    n = capacity r c.v.header.debt.debtor ask (posted c) (ledger c.v).parts ↔
    Amount c r ask n := by
  unfold Amount
  split
  · rename_i h
    rw [full _ _ _ _ _ (h.imp_left fun w => ⟨w, a.1⟩)]
    have b := f.balance
    omega
  · rename_i h
    have hd := (not_or.mp h).2
    cases r with
    | all => exact (h (.inl rfl)).elim
    | each =>
      rw [← portions_ledger _ _ _ hd]
      simp only [capacity, portions, eachAccess _ _ hd]
    | overlap p =>
      have hp : p ∈ c.v.header.members := f.mode.2.2.1
      have d : c.v.header.debt.debtor ∉ [p] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun e => f.roster.2 (e.symm ▸ hp)
      rw [← portions_ledger _ _ _ d]
      simp only [capacity, portions, sameAccess _ _ _ hd a.1]



theorem result (o c ask n) :
    run o c ask = some n ↔ Eligible c.v ask ∧ ∃ r, Basis o c r ∧ Amount c r ask n := by
  rw [capacity_iff]
  constructor
  · rintro ⟨r,f,a,e⟩
    exact ⟨a,r,f,(amount_iff f a n).mp e⟩
  · rintro ⟨a,r,f,e⟩
    exact ⟨r,f,a,(amount_iff f a n).mpr e⟩


theorem early (h : run o c ask=some n) {e : Line} (g : e ∈ receipts c.lines c.stop)
    (k : e.time.through c.start=true) :
    o.birth.earlier e.time=true ∧ e.time.earlier c.start=true ∧
    e.what.delivery.giver=c.v.header.debt.debtor ∧ o.prepayment e.uid=.yes := by
  obtain ⟨r,f,_⟩ := (capacity_iff ..).mp h
  have z := f.dated.2.2.2.2.2 e g
  refine ⟨z.1.2.1,z.2.resolve_left ?_⟩
  simp only [Moment.through_iff] at k
  simp only [Moment.before_iff]
  omega

end Dogma.Personal.Team.OpenTranches.Named
