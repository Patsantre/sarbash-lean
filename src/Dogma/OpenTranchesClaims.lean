import Dogma.OpenTranches

set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches
open Book Book.Account

variable {c : File} {r : Rule} {ask : List Person} {n : Nat}

theorem Facts.roster (f : Facts c r) :
    EventKeys.Unique c.v.header.members ∧ c.v.header.debt.debtor ∉ c.v.header.members := by
  have good := f.current.1.1.2.1
  cases good with
  | add d tail =>
    cases tail with
    | add _ rest => exact ⟨rest, fun h => d (List.mem_cons_of_mem _ h)⟩

theorem Facts.names (f : Facts c r) :
    EventKeys.Unique (c.v.parts.map Part.who) ∧
    c.v.header.debt.debtor ∉ c.v.parts.map Part.who := by
  rcases f.shape.2.2.1 with ⟨_,e⟩ | e
  · rw [e]
    exact ⟨.nil, by simp⟩
  · rw [e]
    exact f.roster

theorem Facts.member (f : Facts c r) {z : Part} (hz : z ∈ c.v.parts) :
    z.who ∈ c.v.header.members ∧ z.who ≠ c.v.header.debt.debtor ∧ posted c z.who ≤ z.face := by
  have h : z.who ∈ c.v.header.members := by
    rcases f.shape.2.2.1 with ⟨_,e⟩ | e
    · simp [e] at hz
    · rw [← e]
      exact List.mem_map.mpr ⟨_,hz,rfl⟩
  refine ⟨h, fun e => f.roster.2 (e ▸ h), f.bounded z ?_⟩
  unfold ledger
  split <;> simp [hz]

theorem Facts.reconcile (f : Facts c r) :
    sum (fun z => posted c z.who) (ledger c.v).parts = received c := by
  apply Allocation.receiptsEqual _ _ _ _ _ f.correct
  unfold ledger
  split
  · exact f.names.1
  · exact .add f.names.2 f.names.1

theorem Facts.face (f : Facts c r) :
    sum Part.face (ledger c.v).parts = c.v.header.debt.units := by
  unfold ledger
  split
  · assumption
  · exact Nat.sub_add_cancel f.shape.2.1

theorem Facts.balance (f : Facts c r) :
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

theorem conserved (h : run c ask = some n) : n + received c ≤ c.v.header.debt.units := by
  obtain ⟨r,f,_,rfl⟩ := (capacity_iff ..).mp h
  rw [← f.reconcile, ← f.face]
  exact covered _ _ _ _ _ f.bounded

theorem noReuse (h : run c ask = some n) {x y : Line}
    (hx : x ∈ receipts c.lines c.stop) (hy : y ∈ receipts c.lines c.stop)
    (same : x.uid = y.uid) : x = y ∧ Allocation.rows c.sheet x = Allocation.rows c.sheet y := by
  obtain ⟨_,f,_⟩ := (capacity_iff ..).mp h
  have e := Trace.unique_id f.fair.2.2.1 (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 same
  exact ⟨e, congrArg _ e⟩


def portions (paid : Person → Nat) (ps : List Person) (xs : List Part) :=
  sum (fun z => if z.who ∈ ps then z.face - paid z.who else 0) xs



def Amount (c : File) (r : Rule) (ask : List Person) (n : Nat) : Prop :=
  if r = .all ∨ c.v.header.debt.debtor ∈ ask then n + received c = c.v.header.debt.units
  else n = portions (posted c) (match r with | .overlap p => [p] | _ => ask) c.v.parts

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

theorem amount_iff (f : Facts c r) (a : Eligible c.v ask) (n : Nat) :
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



theorem result (c ask n) :
    run c ask = some n ↔ Eligible c.v ask ∧ ∃ r, Facts c r ∧ Amount c r ask n := by
  rw [capacity_iff]
  constructor
  · rintro ⟨r,f,a,e⟩
    exact ⟨a,r,f,(amount_iff f a n).mp e⟩
  · rintro ⟨a,r,f,e⟩
    exact ⟨r,f,a,(amount_iff f a n).mpr e⟩

theorem fixedMode (m : Mode c.v r) (ask n) :
    run c ask = some n ↔ Facts c r ∧ Eligible c.v ask ∧ Amount c r ask n := by
  rw [result]
  constructor
  · rintro ⟨a,q,f,h⟩
    have e := Option.some.inj (((mode_iff ..).mpr f.mode).symm.trans ((mode_iff ..).mpr m))
    subst q
    exact ⟨f,a,h⟩
  · rintro ⟨f,a,h⟩
    exact ⟨a,_,f,h⟩

theorem solidary_iff (free : c.v.limited = false) (sil : c.v.change = .silent) (ask n) :
    run c ask = some n ↔ Facts c .all ∧ Eligible c.v ask ∧
      n + received c = c.v.header.debt.units := by
  rw [fixedMode (c := c) (r := .all) ⟨free,sil⟩]
  simp [Amount]



theorem solidary (f : Facts c .all) (a : Eligible c.v ask) :
    run c ask = some (c.v.header.debt.units - received c) := by
  have b := f.balance
  exact (solidary_iff f.mode.1 f.mode.2 ..).mpr ⟨f,a,Nat.sub_add_cancel (by omega)⟩

theorem debtor_iff (hd : c.v.header.debt.debtor ∈ ask) (n) :
    run c ask = some n ↔ Eligible c.v ask ∧ (∃ r, Facts c r) ∧
      n + received c = c.v.header.debt.units := by
  simp only [result, Amount, hd, or_true, if_true, exists_and_right]


theorem debtorIndependent (hd : c.v.header.debt.debtor ∈ ask)
    {b : Allocation.Sheet} {k : Nat} (x : run c ask = some n)
    (y : run {c with sheet := b} ask = some k) : n = k := by
  have a := ((debtor_iff hd _).mp x).2.2
  have d := ((debtor_iff (c := {c with sheet := b}) hd _).mp y).2.2
  exact Nat.add_right_cancel (a.trans d.symm)

theorem shares_iff (lim : c.v.limited = true) (sil : c.v.change = .silent)
    (hd : c.v.header.debt.debtor ∉ ask) (n) :
    run c ask = some n ↔ Facts c .each ∧ Eligible c.v ask ∧
      n = portions (posted c) ask c.v.parts := by
  rw [fixedMode (c := c) (r := .each) ⟨lim,sil⟩]
  simp [Amount,hd]

private theorem onlyOne (pay : Person → Nat) (xs : List Part)
    (unique : EventKeys.Unique (xs.map Part.who)) (z : Part) (h : z ∈ xs) :
    portions pay [z.who] xs = z.face - pay z.who := by
  let rest (y : Part) : Part := ⟨y.who, y.face - pay y.who⟩
  have names : EventKeys.Unique ((xs.map rest).map Part.who) := by
    rw [List.map_map]
    exact unique
  have eq := Allocation.exactly _ names (rest z) (List.mem_map.mpr ⟨_,h,rfl⟩)
  refine Eq.trans ?_ eq
  clear h unique names eq
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [portions, Allocation.towards, rest, sum] at ih ⊢
    rw [ih]



theorem individual_iff (lim : c.v.limited = true) (sil : c.v.change = .silent)
    {z : Part} (hz : z ∈ c.v.parts) (n) :
    run c [z.who] = some n ↔ Facts c .each ∧ n + posted c z.who = z.face := by
  rw [fixedMode (c := c) (r := .each) ⟨lim,sil⟩]
  apply and_congr_right
  intro f
  obtain ⟨mem,ne,b⟩ := f.member hz
  have a : Eligible c.v [z.who] := by simp [Eligible,mem]
  rw [and_iff_right a]
  simp [Amount, Ne.symm ne, onlyOne _ _ f.names.1 z hz]
  omega



theorem overlap_iff {z : Part} (hz : z ∈ c.v.parts) (m : Mode c.v (.overlap z.who))
    (hd : c.v.header.debt.debtor ∉ ask) (n) :
    run c ask = some n ↔ Facts c (.overlap z.who) ∧ Eligible c.v ask ∧
      n + posted c z.who = z.face := by
  rw [fixedMode m]
  apply and_congr_right
  intro f
  have b := (f.member hz).2.2
  apply and_congr_right
  intro _
  simp [Amount, hd, onlyOne _ _ f.names.1 z hz]
  omega



theorem withDebtor (f : Facts c .each) {z : Part} (hz : z ∈ c.v.parts) :
    let d := c.v.header.debt.debtor
    let left := c.v.header.debt.units - received c
    let share := z.face - posted c z.who
    run c [z.who] = some share ∧ run c [d] = some left ∧ run c [d,z.who] = some left ∧
    share ≤ left := by
  have a := (f.member hz).1
  have b := (f.member hz).2.2
  have p := (individual_iff f.mode.1 f.mode.2 hz _).mpr ⟨f, Nat.sub_add_cancel b⟩
  have k := conserved p
  have w : c.v.header.debt.units - received c + received c = c.v.header.debt.units := by omega
  refine ⟨p, (debtor_iff (by simp) _).mpr ⟨?_,⟨_,f⟩,w⟩,
    (debtor_iff (by simp) _).mpr ⟨?_,⟨_,f⟩,w⟩, ?_⟩
  · simp [Eligible]
  · simp [Eligible,a]
  · omega

private theorem allPortions (pay : Person → Nat) (ps : List Person) (xs : List Part)
    (h : xs.map Part.who = ps) :
    portions pay ps xs = sum (fun z => z.face - pay z.who) xs := by
  have sub (x : Part) (hx : x ∈ xs) : x.who ∈ ps := by
    rw [← h]
    exact List.mem_map.mpr ⟨_,hx,rfl⟩
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp sub
    have t := ih b
    simp only [portions] at t
    simp only [portions,sum,if_pos a,t]



theorem uncovered_iff (lim : c.v.limited = true) (sil : c.v.change = .silent) (n) :
    run c c.v.header.members = some n ↔ Facts c .each ∧
      n + received c + (gap c.v - posted c c.v.header.debt.debtor) = c.v.header.debt.units := by
  rw [fixedMode (c := c) (r := .each) ⟨lim,sil⟩]
  apply and_congr_right
  intro f
  have a : Eligible c.v c.v.header.members := by
    refine ⟨?_,fun _ h => List.mem_cons_of_mem _ h⟩
    have len := f.current.1.1.2.2.1
    intro e
    simp [e] at len
  have names : c.v.parts.map Part.who = c.v.header.members := by
    rcases f.shape.2.2.1 with ⟨h,_⟩ | h
    · simp [lim] at h
    · exact h
  rw [and_iff_right a]
  simp [Amount, f.roster.2, allPortions _ _ _ names]
  have b := f.balance
  unfold ledger at b
  split at b
  · unfold gap
    omega
  · simp only [sum] at b
    omega

end Dogma.Personal.Team.OpenTranches
