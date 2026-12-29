import Dogma.NoCoercionRefusal




set_option autoImplicit false
namespace Dogma.Conditions.NoCoercion
open Music VoluntaryBonus




def voluntary (f : File) (e : Item Delivery) :=
  f.facts == .yes && considered f.music f.cut &&
    decide (e ∈ (observed f.music f.cut).payments) && f.music.bonus.direct e &&
    decide (e.uid ∈ f.music.voluntary)

def Given (f : File) (e : Item Delivery) :=
  f.facts = .yes ∧ considered f.music f.cut = true ∧
    e ∈ f.music.payments ∧ e.time.through f.cut = true ∧
    Qualifies f.music.bonus e ∧ e.uid ∈ f.music.voluntary

theorem voluntary_iff (f : File) (e : Item Delivery) :
    voluntary f e = true ↔ Given f e := by
  simp [voluntary,Given,observed,through,List.mem_filter,direct_iff,and_assoc]

def timely (f : File) (e : Item Delivery) :=
  let a := observed f.music f.cut
  voluntary f e && decide (f.outside ∈ f.pass) && assessable a e.time && liked a e.time

def Timely (f : File) (e : Item Delivery) :=
  let a := observed f.music f.cut
  Given f e ∧ f.outside ∈ f.pass ∧ assessable a e.time = true ∧ liked a e.time = true

theorem timely_iff (f : File) (e : Item Delivery) :
    timely f e = true ↔ Timely f e := by
  simp only [timely,Timely,Bool.and_eq_true,voluntary_iff,decide_eq_true_eq,and_assoc]


def total (f : File) (e : Item Delivery) :=
  volume f.music.bonus e.time (observed f.music f.cut).payments

theorem total_iff (f : File) (e : Item Delivery) (n : Nat) :
    total f e = n ↔ Received f.music.bonus e.time (observed f.music f.cut).payments n :=
  received_iff ..

theorem backed_iff (f : File) (e : Item Delivery) :
    Backed f e ↔ Timely f e ∧ total f e ≤ f.music.bonus.units := by
  simp only [Backed,Timely,Given,considered,total,← received_iff,Bool.and_eq_true]
  simp only [observed,through,List.mem_filter,and_assoc]
  constructor
  · rintro ⟨yes,x,t,p,a,m,b,q,u,l,_,rfl,k⟩
    exact ⟨yes,t,p,m,b,q,u,x,a,l,k⟩
  · rintro ⟨yes,t,p,m,b,q,u,x,a,l,k⟩
    exact ⟨yes,x,t,p,a,m,b,q,u,l,_,rfl,k⟩

inductive Disposition where
  | keep (units : Nat)
  | excess (kept : Nat) (request : Bond)
  deriving Repr, DecidableEq





def disposition (f : File) (e : Item Delivery) (split : Evidence) : Option Disposition :=
  let p := total f e
  let face := f.music.bonus.units
  if timely f e then
    if p ≤ face then some (.keep e.what.units)
    else if split = .yes then
      match e.what.object with
      | .money c =>
        let k := e.what.units - (p - face)
        (Gain.recover (transfer e c k)).map (Disposition.excess k)
      | _ => none
    else none
  else none

variable {f : File} {e : Item Delivery}

theorem keep_iff (g : File) (p : Item Delivery) (s : Evidence) (k : Nat) :
    disposition g p s = some (.keep k) ↔ Backed g p ∧ p.what.units = k := by
  rw [backed_iff,← timely_iff]
  unfold disposition
  dsimp only
  split
  · split
    · simp_all
    · rename_i h
      simp only [h,and_false,false_and,iff_false]
      split
      · split
        · cases Gain.recover _ <;> simp
        · simp
      · simp
  · simp_all

theorem defense_iff (g : File) (p : Item Delivery) (q : Bond) (s : Evidence) :
    recovery g p q = some none ↔
      q = reverseClaim p ∧ disposition g p s = some (.keep p.what.units) := by
  simp [recovery_iff,keep_iff]

theorem Timely.money (h : Timely f e) :
    e.what.giver ≠ e.what.recipient ∧ ∃ c, e.what.object = .money c := by
  have prop := h.1.2.1
  simp only [considered,proper,Bool.and_eq_true,and_assoc,observed] at prop
  obtain ⟨diff,_,_,_,c,currency⟩ := (monetary_iff _).mp prop.2.1
  obtain ⟨_,_,⟨g,r,_,obj,_⟩,_⟩ := h.1.2.2.2.2.1
  exact ⟨by rwa [← g,← r],c,obj.symm.trans currency⟩



theorem excess_iff (g : File) (p : Item Delivery) (s : Evidence) (k : Nat) (q : Bond) :
    disposition g p s = some (.excess k q) ↔
      Timely g p ∧ s = .yes ∧
      ∃ v, Received g.music.bonus p.time (observed g.music g.cut).payments v ∧
        g.music.bonus.units < v ∧ k = p.what.units - (v - g.music.bonus.units) ∧
        ∃ n, 0 < n ∧ k + n = p.what.units ∧
          q = {reverseClaim p with units := n} := by
  simp only [← total_iff]
  by_cases h : Timely g p
  · obtain ⟨diff,c,cur⟩ := h.money
    simp only [disposition,(timely_iff ..).mpr h,if_true,h,true_and,cur]
    by_cases full : total g p ≤ g.music.bonus.units
    · simp [full,Nat.not_lt.mpr full]
    · have gt := Nat.lt_of_not_ge full
      by_cases ev : s = .yes
      · simp only [if_neg full,ev,if_true,true_and]
        let a := p.what.units - (total g p - g.music.bonus.units)
        have pos : 0 < p.what.units := h.1.2.2.2.2.1.2.2.2
        have less : a < p.what.units := by dsimp only [a]; omega
        have res : Gain.recover (transfer p c a) =
            some {reverseClaim p with units := p.what.units - a} := by
          apply (Gain.recover_iff ..).mpr
          exact ⟨diff,rfl,_,Nat.sub_pos_of_lt less,Nat.add_sub_of_le (Nat.le_of_lt less),
            by simp [transfer,reverseClaim,Gain.restore,cur]⟩
        rw [res]
        simp only [Option.map,Option.some.injEq,Disposition.excess.injEq]
        constructor
        · rintro ⟨rfl,rfl⟩
          exact ⟨_,rfl,gt,rfl,_,Nat.sub_pos_of_lt less,
            Nat.add_sub_of_le (Nat.le_of_lt less),rfl⟩
        · rintro ⟨_,rfl,_,rfl,n,_,eq,rfl⟩
          have en : p.what.units - a = n := by dsimp only [a]; omega
          exact ⟨rfl,by rw [en]⟩
      · simp [full,ev]
  · simp [disposition,timely_iff,h]

theorem disposition_none_iff (g : File) (p : Item Delivery) (s : Evidence) :
    disposition g p s = none ↔
      ¬ (Timely g p ∧ (total g p ≤ g.music.bonus.units ∨ s = .yes)) := by
  constructor
  · rintro missing ⟨h,ev⟩
    by_cases full : total g p ≤ g.music.bonus.units
    · have ok := (keep_iff g p s _).mpr ⟨(backed_iff ..).mpr ⟨h,full⟩,rfl⟩
      rw [missing] at ok
      contradiction
    · let k := p.what.units - (total g p - g.music.bonus.units)
      have pos : 0 < p.what.units := h.1.2.2.2.2.1.2.2.2
      have lt : k < p.what.units := by dsimp only [k]; omega
      have ok := (excess_iff g p s k _).mpr
        ⟨h,ev.resolve_left full,_,(total_iff ..).mp rfl,Nat.lt_of_not_ge full,rfl,
          _,Nat.sub_pos_of_lt lt,Nat.add_sub_of_le (Nat.le_of_lt lt),rfl⟩
      rw [missing] at ok
      contradiction
  · intro missing
    cases eq : disposition g p s with
    | none => rfl
    | some a =>
      apply False.elim
      apply missing
      cases a with
      | keep k =>
        obtain ⟨h,full⟩ := (backed_iff ..).mp ((keep_iff ..).mp eq).1
        exact ⟨h,Or.inl full⟩
      | excess k q =>
        obtain ⟨h,ev,_⟩ := (excess_iff ..).mp eq
        exact ⟨h,Or.inr ev⟩




def alternative (g : File) (p : Item Delivery) (q : Bond) (d : Docket) : Option Bool :=
  if recovery g p q = some none ∧ rest (without g p) = p.what.units then
    free (without g p) d
  else none




theorem alternative_some_iff (g : File) (p : Item Delivery) (q : Bond) (d : Docket) (b : Bool) :
    alternative g p q d = some b ↔
      History (without g p) p.what.units ∧ Covered (without g p) d ∧
      q = reverseClaim p ∧ Backed g p ∧ (b = true ↔ Clear (without g p) d.sources) := by
  have both := free_some_iff (without g p) d b
  unfold alternative
  constructor
  · split
    · next ok =>
      intro eq
      obtain ⟨pay,m⟩ := ok
      obtain ⟨rev,bk,_⟩ := (recovery_iff ..).mp pay
      obtain ⟨⟨⟨_,h⟩,v⟩,t⟩ := both.mp eq
      exact ⟨(h.amount.symm.trans m) ▸ h,v,rev,bk,t⟩
    · simp
  · rintro ⟨h,v,rev,bk,t⟩
    rw [if_pos ⟨(recovery_iff ..).mpr ⟨rev,bk,rfl⟩,h.amount⟩]
    exact both.mpr ⟨⟨⟨_,h⟩,v⟩,t⟩

theorem alternative_iff (g : File) (p : Item Delivery) (q : Bond) (d : Docket) :
    alternative g p q d = some true ↔
      History (without g p) p.what.units ∧ Clear (without g p) d.sources ∧
      Covered (without g p) d ∧ q = reverseClaim p ∧ Backed g p := by
  rw [alternative_some_iff]
  simp only [true_iff]
  exact ⟨fun ⟨h,v,eq,b,c⟩ => ⟨h,c,v,eq,b⟩,fun ⟨h,c,v,eq,b⟩ => ⟨h,v,eq,b,c⟩⟩

theorem pair_iff (g : File) (p : Item Delivery) (q : Bond) (d : Docket) :
    alternative g p q d = some true ↔
      paired g p q = true ∧ Covered (without g p) d ∧ NoExtra (without g p) d.sources := by
  rw [alternative_iff,paired_iff]
  constructor
  · rintro ⟨h,c,v,eq,b⟩
    obtain ⟨safe,no⟩ := (clear_iff h _).mp c
    exact ⟨⟨h,safe,eq,b⟩,v,no⟩
  · rintro ⟨⟨h,safe,eq,b⟩,v,no⟩
    exact ⟨h,(clear_iff h _).mpr ⟨safe,no⟩,v,eq,b⟩

theorem alternatives {g : File} {p : Item Delivery} {q : Bond} {d : Docket}
    (ok : alternative g p q d = some true) :
    let f := without g p
    voluntary g p = true ∧ disposition g p .unknown = some (.keep p.what.units) ∧
    recovery g p q = some none ∧ rest g = 0 ∧ g.music.fee.direct p = false ∧
    power f = some (.absolute g.music.bonus.debtor) ∧
    Music.collectible (reading f.step) f.music f.cut = some 0 ∧
    (∀ x, principal f x true = p.what.units ∧ principal f x false = 0 ∧
      effects f d x = some []) ∧ unrestricted f d = .unknown := by
  obtain ⟨h,c,v,eq,b⟩ := (alternative_iff ..).mp ok
  have adm : Valid (without g p) d := ⟨⟨_,h⟩,v⟩
  obtain ⟨safe,_⟩ := (clear_iff h _).mp c
  have step := ((lastWord_iff _).mp (h.safe_iff.mp safe).1).2
  obtain ⟨_,z,apart,never,_⟩ := paid_in_full ((pair_iff ..).mp ok).1
  dsimp only
  refine ⟨(voluntary_iff ..).mpr ((backed_iff ..).mp b).1.1,
    (keep_iff ..).mpr ⟨b,rfl⟩,(recovery_iff ..).mpr ⟨eq,b,rfl⟩,z,apart,
    (power_iff _).mpr ⟨h.1,distinct_parties _ h.2.1,c.1⟩,?_,?_,?_⟩
  · rw [step]
    exact never
  · intro x
    refine ⟨(safe x).1,(safe x).2.1,?_⟩
    have empty := (empty_iff adm x).mpr (c.2 x)
    rw [effects,if_pos ((validInput_iff ..).mpr adm)]
    cases e : live (without g p) d x <;> simp [e,List.isEmpty] at empty ⊢
  · apply (open_boundary ..).1.mpr
    rw [(free_iff ..).mpr ⟨adm,c⟩]
    decide

end Dogma.Conditions.NoCoercion
