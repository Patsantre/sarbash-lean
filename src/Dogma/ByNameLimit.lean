import Dogma.ByNameOrder
set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Named
open Book Book.Account
variable {o : Opening} {c : File} {r : Rule} {ask : List Person} {n : Nat}

theorem Basis.member (f : Basis o c r) {z : Part} (hz : z ∈ c.v.parts) :
    z.who ∈ c.v.header.members ∧ z.who ≠ c.v.header.debt.debtor ∧ posted c z.who ≤ z.face := by
  have h : z.who ∈ c.v.header.members := by
    rcases f.layout.2.2.1 with ⟨_,e⟩ | ⟨_,k⟩
    · rw [e] at hz; cases hz
    · exact (k _).mp (List.mem_map.mpr ⟨_,hz,rfl⟩)
  refine ⟨h, fun e => f.roster.2 (e ▸ h), f.bounded z ?_⟩
  unfold ledger
  split <;> simp [hz]

theorem fixedMode (m : Mode c.v r) (ask n) :
    run o c ask = some n ↔ Basis o c r ∧ Eligible c.v ask ∧ Amount c r ask n := by
  rw [result]
  constructor
  · rintro ⟨a,q,f,h⟩
    have e := Option.some.inj (((mode_iff ..).mpr f.mode).symm.trans ((mode_iff ..).mpr m))
    subst q
    exact ⟨f,a,h⟩
  · rintro ⟨f,a,h⟩
    exact ⟨a,_,f,h⟩

theorem solidary_iff (free : c.v.limited = false) (sil : c.v.change = .silent) (ask n) :
    run o c ask = some n ↔ Basis o c .all ∧ Eligible c.v ask ∧
      n + received c = c.v.header.debt.units := by
  rw [fixedMode (c := c) (r := .all) ⟨free,sil⟩]
  simp [Amount]

theorem debtor_iff (hd : c.v.header.debt.debtor ∈ ask) (n) :
    run o c ask = some n ↔ Eligible c.v ask ∧ (∃ r, Basis o c r) ∧
      n + received c = c.v.header.debt.units := by
  simp only [result, Amount, hd, or_true, if_true, exists_and_right]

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
    run o c [z.who] = some n ↔ Basis o c .each ∧ n + posted c z.who = z.face := by
  rw [fixedMode (c := c) (r := .each) ⟨lim,sil⟩]
  apply and_congr_right
  intro f
  obtain ⟨mem,ne,b⟩ := f.member hz
  have a : Eligible c.v [z.who] := by simp [Eligible,mem]
  rw [and_iff_right a]
  simp [Amount, Ne.symm ne, onlyOne _ _ f.names.1 z hz]
  omega

theorem withDebtor (f : Basis o c .each) {z : Part} (hz : z ∈ c.v.parts) :
    let d := c.v.header.debt.debtor
    let left := c.v.header.debt.units - received c
    let share := z.face - posted c z.who
    run o c [z.who] = some share ∧ run o c [d] = some left ∧ run o c [d,z.who] = some left ∧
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

theorem restore (d : o.birth.through c.start=true)
    (k : OpenTranches.run c ask=some n) : run o c ask=some n := by
  obtain ⟨r,f,a,v⟩ := (OpenTranches.capacity_iff ..).mp k
  refine (capacity_iff ..).mpr ⟨r,⟨f.current,?_,f.mode,?_,f.correct,f.bounded⟩,a,v⟩
  · refine ⟨f.shape.1,f.shape.2.1,?_,f.shape.2.2.2⟩
    rcases f.shape.2.2.1 with e|e
    · exact .inl e
    · exact .inr ⟨f.names.1,fun _ => by rw [e]⟩
  · obtain ⟨x,y,z,i,p⟩ := f.fair
    rw [headLedger] at y
    refine ⟨d,x,y,z,i,?_⟩
    intro e h
    obtain ⟨u,w⟩ := List.mem_filter.mp h
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    obtain ⟨g,l,m⟩ := p e a b w
    refine ⟨⟨g,?_,m⟩,.inl l⟩
    rw [Moment.through_iff] at d
    rw [Moment.before_iff] at l ⊢
    omega
end Dogma.Personal.Team.OpenTranches.Named
