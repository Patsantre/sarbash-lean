import Dogma.InnerAccount




set_option autoImplicit false
namespace Dogma.InnerGift
open Replacement

def admissible (f : Facts) :=
  Instalments.admissible (Foreign.parts f.t) f.t.frame.asDebtor

def Size (f : Facts) :=
  f.act.what.units = f.bond.units ∨
  Instalments.Divisible (Foreign.parts f.t) f.t.frame.asDebtor

theorem size_iff (f) (e : Executed f) : admissible f = true ↔ Size f := by
  rw [admissible, Instalments.admissible_iff]
  exact or_congr (and_iff_right e.2.1.1) Iff.rfl

theorem actual (f) (e : Executed f) (s : Size f) (place : Key) (t : Moment) :
    Instalments.actual (Foreign.parts f.t) ⟨f.t.frame.asDebtor, place, f.received⟩ t =
      if f.act.time.through t then Foreign.residual f.t f.received else settle f.bond.units 0 := by
  have a := (size_iff _ e).mpr s
  have d := (direct_iff ..).mpr e.2.1.1
  have r := (Foreign.receipt_iff ..).mpr e
  unfold admissible at a
  simp only [Foreign.residual, r, if_true]
  simp only [Instalments.actual, a, e.2.2, Bool.and_self, if_true]
  simp only [balance, volume, Foreign.parts, d, and_true, Nat.add_zero]
  change settle f.bond.units (if f.act.time.through t then f.act.what.units else 0) = _
  split <;> rfl

def address (b : Bond) := (b.deal,b.key)

def applied (f : Facts) (d : DebtCredit) :=
  (!f.t.frame.assigned || Actor.aligned f.t.frame d.against) &&
  address d.against != address f.bond &&
  d.against.debtor == f.person && d.against.creditor == f.bond.debtor &&
  d.against.object == f.bond.object && d.against.conduct == .doAct &&
  d.allocation == f.act.uid && decide (0 < d.amount ∧ d.amount ≤ d.against.units)

def Applied (f : Facts) (d : DebtCredit) :=
  (Actor.Commissioned f.t.frame → Actor.Aligned f.t.frame d.against) ∧
  address d.against ≠ address f.bond ∧
  d.against.debtor = f.person ∧ d.against.creditor = f.bond.debtor ∧
  d.against.object = f.bond.object ∧ d.against.conduct = .doAct ∧
  d.allocation = f.act.uid ∧ 0 < d.amount ∧ d.amount ≤ d.against.units

theorem applied_iff (f d) : applied f d = true ↔ Applied f d := by
  have u (p q : Bool) : (!p || q) = true ↔ (p=true → q=true) := by cases p <;> simp
  simp only [applied, Applied, Bool.and_eq_true, u, Actor.assigned_iff, Actor.aligned_iff,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem order (f d) (h : Applied f d) (a : Actor.Commissioned f.t.frame) :
    ∃ z ∈ f.t.frame.directions, Actor.Instruction f.bond f.act z ∧
      z.uid ≠ f.act.uid ∧ z.time.earlier f.act.time = true ∧
      (z.what.internalDeal,z.what.internalKey) = address d.against := by
  obtain ⟨z,m,i⟩ := a.2
  obtain ⟨u,t,b,k⟩ := (h.1 a).2 z m i
  exact ⟨z,m,i,u,t,Prod.ext b k⟩

theorem uniqueAddress (f d d') (a : Actor.Commissioned f.t.frame)
    (h : Applied f d) (j : Applied f d') : address d.against = address d'.against := by
  obtain ⟨z,m,i,_,_,e⟩ := order f d h a
  obtain ⟨_,_,b,k⟩ := (j.1 a).2 z m i
  exact e.symm.trans (Prod.ext b k)

theorem oldOwn (f d) (e : Executed f) :
    Own f d ↔ Applied f d ∧ d.against.key ≠ f.bond.key := by
  constructor
  · rintro ⟨h,u,v,k,o,c,y,p,b⟩
    refine ⟨⟨?_,fun eq => k (congrArg Prod.snd eq),u,v,o,c,y,p,b⟩,k⟩
    intro a
    exact (h.resolve_left (fun n => n a)).2.2.2.2.2.2.2.1
  rintro ⟨⟨h,_,u,v,o,c,y,p,b⟩,k⟩
  refine ⟨?_,u,v,k,o,c,y,p,b⟩
  by_cases a : Actor.Commissioned f.t.frame
  · obtain ⟨z,m,i⟩ := a.2
    obtain ⟨_,_,r,s⟩ := (h a).2 z m i
    exact .inr ⟨e.1,e.2.1,k,u,v,o.trans e.2.1.1.2.2.1.2.2.2.1,c,h a,z,m,i,r,s⟩
  exact .inl a



def surface (f : Facts) : Facts := {f with own:=none, otherCompensation:=covered f}

theorem coverage (f) : covered (surface f) = covered f := Nat.zero_add _

theorem rejoin (f : Facts) :
    Coherent f ↔ (∀ d, f.own=some d → Own f d) ∧ Coherent (surface f) := by
  have t : ∀ d, (surface f).own = some d → Own (surface f) d := by
    intro d h
    cases h
  unfold Coherent
  rw [and_iff_right t, coverage]
  exact Iff.rfl

def clear (f : Facts) :=
  Foreign.taken f.t f.received && admissible f && f.own.all (applied f) &&
    consistent (surface f)

def Clear (f : Facts) :=
  Executed f ∧ Size f ∧ (∀ d, f.own=some d → Applied f d) ∧ Coherent (surface f)

theorem clear_iff (f) : clear f = true ↔ Clear f := by
  have o : f.own.all (applied f) = true ↔ ∀ d, f.own=some d → Applied f d := by
    cases f.own <;> simp [Option.all,applied_iff]
  have t : Foreign.taken f.t f.received = true ↔ Executed f := Foreign.receipt_iff ..
  simp only [clear, Clear, Bool.and_eq_true, and_assoc, t, o, consistent_iff]
  exact and_congr_right fun h => and_congr_left fun _ => size_iff _ h

def OldKeys (f : Facts) := ∀ d, f.own=some d → d.against.key ≠ f.bond.key

theorem original (f) :
    (Executed f ∧ Size f ∧ Coherent f) ↔ Clear f ∧ OldKeys f := by
  rw [rejoin]
  constructor
  · rintro ⟨e,s,h,c⟩
    exact ⟨⟨e,s,fun d a => ((oldOwn _ _ e).mp (h d a)).1,c⟩,
      fun d a => ((oldOwn _ _ e).mp (h d a)).2⟩
  rintro ⟨⟨e,s,h,c⟩,k⟩
  exact ⟨e,s,fun d a => (oldOwn _ _ e).mpr ⟨h d a,k d a⟩,c⟩

theorem coverBound (f) (h : Clear f) : covered f ≤ f.paid := by
  have k := h.2.2.2.2.1
  rw [coverage] at k
  exact k

theorem paid (f) (e : Executed f) : f.paid=f.act.what.units :=
  if_pos ((Foreign.receipt_iff ..).mpr e)

theorem charged (f d) (h : Clear f) (a : f.own=some d) :
    0 < d.amount ∧ d.amount ≤ d.against.units ∧
    d.amount + f.otherCompensation ≤ f.paid ∧ f.paid ≤ f.bond.units := by
  obtain ⟨_,_,_,_,_,_,_,p,b⟩ := h.2.2.1 d a
  have k := coverBound _ h
  simp only [covered,a,Option.map,Option.getD] at k
  exact ⟨p,b,k,(paid_bounds _ h.1).2⟩



def internalBalance (f : Facts) : Option (Nat × Nat) :=
  if clear f then f.own.map fun d => (f.bond.units-f.paid,d.against.units-d.amount)
  else none

theorem pair_iff (f p k) :
    internalBalance f = some (p,k) ↔ Clear f ∧ ∃ d, f.own=some d ∧
      p+f.paid=f.bond.units ∧ k+d.amount=d.against.units := by
  have ar (h : Clear f) (d) (g : f.own=some d) :
      (f.bond.units-f.paid,d.against.units-d.amount) = (p,k) ↔
        p+f.paid=f.bond.units ∧ k+d.amount=d.against.units := by
    obtain ⟨_,b,_,u⟩ := charged f d h g
    rw [Prod.mk.injEq]
    omega
  unfold internalBalance
  split
  · next a =>
    have h := (clear_iff f).mp a
    rw [Option.map_eq_some',and_iff_right h]
    exact exists_congr fun d => and_congr_right (ar h d)
  · next a => simp [← clear_iff,a]

theorem oldBalance (f) (s : Size f) (k : OldKeys f) :
    internalBalance f = Replacement.internalBalance f := by
  have same (p q) : internalBalance f = some (p,q) ↔
      Replacement.internalBalance f = some (p,q) := by
    rw [pair_iff,Replacement.inner_iff,← and_assoc (a:=Coherent f)]
    exact and_congr_left fun _ =>
      ⟨fun c => ⟨((original f).mpr ⟨c,k⟩).2.2,c.1⟩,
       fun ⟨c,e⟩ => ((original f).mp ⟨e,s,c⟩).1⟩
  cases a : internalBalance f with
  | some x => exact ((same x.1 x.2).mp a).symm
  | none =>
    cases b : Replacement.internalBalance f with
    | none => rfl
    | some x => exact a.symm.trans ((same x.1 x.2).mpr b)



def binds (f : Facts) (x : Inner.GiftRecord) :=
  x.id != f.act.uid && x.about==f.bond && x.payment==f.act &&
  x.settled.through f.act.time && f.gift==some x.will

def Bound (f : Facts) (x : Inner.GiftRecord) :=
  x.id ≠ f.act.uid ∧ x.about=f.bond ∧ x.payment=f.act ∧
    x.settled.through f.act.time=true ∧ f.gift=some x.will

theorem binds_iff (f x) : binds f x = true ↔ Bound f x := by
  simp [binds,Bound,and_assoc]

def fulfills (f : Facts) (x : Inner.GiftRecord) := binds f x && clear f

theorem giftOnly (f g) (h : Clear f) (w : f.gift = some g) :
    Gift f g ∧ covered f = 0 ∧ f.own=none ∧ Coherent f := by
  obtain ⟨t,z⟩ := h.2.2.2.2.2.1 g w
  rw [coverage] at z
  have empty : f.own=none := by
    cases a : f.own with
    | none => rfl
    | some d =>
      have p := (charged _ _ h a).1
      simp only [covered,a,Option.map,Option.getD] at z
      omega
  exact ⟨t,z,empty,(rejoin f).mpr ⟨by simp [empty],h.2.2.2⟩⟩

theorem gift_iff (f x) :
    fulfills f x=true ↔ Bound f x ∧ Gift f x.will ∧ covered f=0 ∧
      f.own=none ∧ Coherent f ∧ Executed f ∧ Size f := by
  rw [fulfills,Bool.and_eq_true,binds_iff,clear_iff]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨g,z,n,c⟩ := giftOnly _ _ h b.2.2.2.2
    exact ⟨b,g,z,n,c,h.1,h.2.1⟩
  rintro ⟨b,_,_,_,c,e,s⟩
  exact ⟨b,((original _).mp ⟨e,s,c⟩).1⟩

theorem oldGift (f x) :
    Inner.fulfills f x=true ↔ fulfills f x=true ∧ f.paid=f.bond.units := by
  rw [Inner.completed,gift_iff]
  constructor
  · rintro ⟨i,a,u,t,w,g,z,c,e,m⟩
    have s : Size f := .inl ((paid f e).symm.trans m)
    have n := (giftOnly _ _ ((original _).mp ⟨e,s,c⟩).1 w).2.2.1
    exact ⟨⟨⟨i,a,u,t,w⟩,g,z,n,c,e,s⟩,m⟩
  rintro ⟨⟨⟨i,a,u,t,w⟩,g,z,_,c,e,_⟩,m⟩
  exact ⟨i,a,u,t,w,g,z,c,e,m⟩

theorem giftAmount (f x) (h : fulfills f x=true) :
    internalBalance f=none ∧ f.otherCompensation=0 ∧
    f.paid=x.payment.what.units ∧ 0<f.paid ∧
    f.bond.units-f.paid+f.paid=f.bond.units ∧
    (Inner.fulfills f x=true ↔ f.bond.units-f.paid=0) := by
  obtain ⟨b,_,z,n,_,e,_⟩ := (gift_iff ..).mp h
  obtain ⟨p,k⟩ := paid_bounds _ e
  rw [oldGift,and_iff_right h]
  simp [covered,n] at z
  exact ⟨by simp [internalBalance,n],z,by rw [b.2.2.1,paid f e],p,by omega,by omega⟩

theorem collision (f d) (g : f.own=some d) (same : d.against.key=f.bond.key) :
    Replacement.internalBalance f = none ∧
    (∀ v, solution v f=.unreconciled) ∧ (∀ v l x, issue v f l x=none) := by
  have bad : consistent f=false := by
    cases a : consistent f with
    | false => rfl
    | true => exact False.elim ((((consistent_iff f).mp a).1 d g).2.2.2.1 same)
  have u (v) : solution v f=.unreconciled := by simp [solution,bad]
  exact ⟨by simp [Replacement.internalBalance,g,bad],u,by simp [issue,u]⟩

theorem pairAgreement (f d) (h : Clear f) (g : f.own=some d)
    (k : d.against.key ≠ f.bond.key) (a : Actor.Commissioned f.t.frame)
    (all : d.amount=f.paid) :
    Actor.pairBalances f.t.frame d.against f.received = internalBalance f := by
  have own := (oldOwn _ _ h.1).mpr ⟨h.2.2.1 d g,k⟩
  have tri := own.1.resolve_left (fun n => n a)
  obtain ⟨_,b,_,u⟩ := charged f d h g
  have same : f.t.frame.proposal.what.units = d.amount := (paid f h.1).symm.trans all.symm
  have ok := (clear_iff f).mpr h
  simp only [internalBalance,ok,if_true,g,Option.map]
  apply (Actor.pair_iff ..).mpr
  simp only [h.1.2.2,if_true,same,all]
  exact ⟨tri,all ▸ b,Nat.sub_add_cancel u,by omega⟩

end Dogma.InnerGift
