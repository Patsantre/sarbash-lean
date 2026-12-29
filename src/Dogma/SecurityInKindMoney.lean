import Dogma.SecurityInKind

set_option autoImplicit false
namespace Dogma.SecurityInKind
open Cession
open Personal.Transfer (Fund)



theorem legacy_iff (c r x t p s) :
    change r (entry c x) t p = some s ↔
    Base c r x t ∧ (∃ k, r.b.object = .money k) ∧ p = true ∧
    Split r x.move (min r.b.units x.raw.attributed) s := by
  rw [change_iff]
  have a : Suitable r.b (posted x) (c.deed.funding c.secured) ↔
      (r.b.conduct = .doAct ∧ ∃ k, r.b.object = .money k) ∧
      {c.secured with units:=r.b.units} = r.b := by
    cases c.deed <;> exact Iff.rfl
  simp only [Change,entry,Trigger,a,count,Base]
  constructor
  · rintro ⟨kn,dt,m,n,k,⟨u,b,⟨act,o⟩,same⟩,_,p,s⟩
    exact ⟨⟨kn,dt,m,n,k,u,b,act,same⟩,o,p,s⟩
  · rintro ⟨⟨kn,dt,m,n,k,u,b,act,same⟩,o,p,s⟩
    exact ⟨kn,dt,m,n,k,⟨u,b,⟨act,o⟩,same⟩,Nat.lt_min.mpr ⟨n,b.2.2.2.2.2.2.2.1⟩,p,s⟩



theorem cash_iff (c r used x t s) :
    (assess .money c r used x t).map Award.share = some s ↔
      Conditions .money c r used x ∧ change r (entry c x) t true = some s := by
  rw [legacy_iff]
  constructor
  · intro h
    obtain ⟨z,g,rfl⟩ := Option.map_eq_some.mp h
    obtain ⟨b,f,_,d,_⟩ := (assess_iff ..).mp g
    rw [Nat.min_eq_right (bounds f).2.1]
    exact ⟨f,b,f.1,rfl,d⟩
  · rintro ⟨f,b,_,_,w⟩
    rw [Nat.min_eq_right (bounds f).2.1] at w
    have a : assess .money c r used x t = some (award c r used x) :=
      (assess_iff ..).mpr ⟨b,f,(effect_iff _ _ _ _ _ (bounds f).2.2).mp rfl⟩
    rw [a]
    exact congrArg some ((split_iff ..).mpr w)

def original (c : Cover) (x : Act) : Event :=
  ⟨x.move,.expense (c.deed.funding c.secured) x.raw,x.known⟩

theorem original_iff (c r x t p s) :
    change r (original c x) t p = some s ↔
      x.raw.delivery.time = x.move.date ∧ change r (entry c x) t p = some s := by
  have eq (h : x.raw.delivery.time = x.move.date) : entry c x = original c x := by
    simp [entry,original,posted,←h]
  constructor
  · intro h
    have a : Paid r x.move x.raw := ((change_iff ..).mp h).2.2.2.2.2.1.2.1
    exact ⟨a.2.1,by rw [eq a.2.1]; exact h⟩
  · rintro ⟨d,a⟩
    rwa [eq d] at a

theorem rawCash {c r used x t z} (h : assess .money c r used x t = some z) (p) :
    change r (original c x) t p = some z.share ↔
    x.raw.delivery.time = x.move.date ∧ p = true := by
  obtain ⟨b,f,_,s,_⟩ := (assess_iff ..).mp h
  rw [original_iff,legacy_iff,Nat.min_eq_right (bounds f).2.1]
  exact and_congr_right fun _ =>
    ⟨fun a => a.2.2.1,fun a => ⟨b,f.1,a,s⟩⟩

def fund (i : Personal.Instrument) (c : Cover) (r : Right) (used : Nat) (x : Act) : Fund :=
  ⟨i,x.triggered == .yes,r,x.move,posted x,used,c.secured⟩

theorem permitted {v c r used x i k} (doc : c.deed = .surety i k)
    (q : Conditions v c r used x) :
    Personal.Transfer.permitted (fund i c r used x) := by
  obtain ⟨_,a,l,_,_,_,id,_,_,_,_,_,_,b,d⟩ := q
  rw [doc] at a l id
  obtain ⟨f,g,e,j,u,_,y,w,_⟩ := l
  refine ⟨f,(Personal.selected i r.b).mpr ⟨e,j,u⟩,by simp [fund,g],id,y,w,?_,b⟩
  simp only [Personal.Transfer.remaining,fund,posted]
  cases h : i.totalPaymentLimit with
  | none => exact b
  | some n =>
    have eq : c.cap = n := by
      cases v with
      | money => exact a.2.2 n h
      | material | direct => simp [Route,h] at a
    change x.raw.attributed ≤ n - used
    omega

def Known (x : Act) (t : Moment) :=
  ∃ d, x.known = some d ∧ x.move.date.through d = true ∧ d.through t = true

theorem timing (c r x i k t s) (doc : c.deed = .surety i k) (used : Nat) :
    change r (entry c x) t true = some s ↔
    Known x t ∧ change r (Personal.Transfer.entry (fund i c r used x)) t true = some s := by
  simp only [change_iff,Change,Known,entry,Personal.Transfer.entry,fund,doc,Deed.funding]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a,⟨x.move.date,rfl,by simp [Moment.through],b⟩,b,e⟩
  · rintro ⟨a,_,e⟩
    exact ⟨a,e⟩

theorem surety_iff (c r used x t i k u) (doc : c.deed = .surety i k) :
    (assess .money c r used x t).map (fun a => Personal.Transfer.Comparison.effect a.share) =
      some u ↔
    Conditions .money c r used x ∧ Known x t ∧
      Personal.Transfer.result (fund i c r used x) t = some u := by
  rw [Personal.Transfer.together]
  constructor
  · intro h
    obtain ⟨z,g,rfl⟩ := Option.map_eq_some.mp h
    have a := (cash_iff c r used x t z.share).mp (by rw [g]; rfl)
    obtain ⟨w,y⟩ := (timing _ _ _ _ _ _ _ doc used).mp a.2
    exact ⟨a.1,w,permitted doc a.1,congrArg (Option.map Personal.Transfer.Comparison.effect) y⟩
  · rintro ⟨f,w,_,g⟩
    obtain ⟨s,j,rfl⟩ := Option.map_eq_some.mp g
    have a := (cash_iff c r used x t s).mpr ⟨f,(timing _ _ _ _ _ _ _ doc used).mpr ⟨w,j⟩⟩
    obtain ⟨z,u,rfl⟩ := Option.map_eq_some.mp a
    rw [u]
    rfl

theorem oldRejects (c r x t p) (o : tangible r.b.object = true) :
    change r (entry c x) t p = none ∧ change r (original c x) t p = none := by
  have a : change r (entry c x) t p = none := by
    cases h : change r (entry c x) t p with
    | none => rfl
    | some s =>
      obtain ⟨_,⟨k,e⟩,_⟩ := (legacy_iff ..).mp h
      simp [e,tangible] at o
  refine ⟨a,?_⟩
  cases h : change r (original c x) t p with
  | none => rfl
  | some s =>
    have b := ((original_iff ..).mp h).2
    rw [a] at b
    contradiction




def asRight (r : Right) (o : Object) : Right := {r with b:={r.b with object:=o}}

def asShare (s : Share) (o : Object) : Share :=
  {s with prior:=asRight s.prior o,acquired:=asRight s.acquired o}

def asAct (x : Act) (o : Object) : Act :=
  {x with raw:={x.raw with delivery:={x.raw.delivery with
    what:={x.raw.delivery.what with object:=o}}}}

def asCover (c : Cover) (o : Object) : Cover :=
  {c with secured:={c.secured with object:=o},unit:=o}

def Aligned (c : Cover) (r : Right) (x : Act) :=
  c.secured.object = r.b.object ∧ x.raw.delivery.what.object = r.b.object

theorem aligned {c r x t} (b : Base c r x t) : Aligned c r x := by
  obtain ⟨_,_,_,_,_,_,p,_,e⟩ := b
  have w := congrArg Bond.object e
  exact ⟨w,p.2.2.2.2.2.2.1⟩

theorem sameBase (c r x t o) (a : Aligned c r x) :
    Base (asCover c o) (asRight r o) (asAct x o) t ↔ Base c r x t := by
  have same : ({(asCover c o).secured with units:=(asRight r o).b.units} = (asRight r o).b) ↔
      {c.secured with units:=r.b.units} = r.b := by
    constructor
    · intro h
      have q := congrArg (fun b : Bond => {b with object:=r.b.object}) h
      simp only [asCover,asRight] at q
      simp only [a.1]
      exact q
    · intro h
      exact congrArg (fun b : Bond => {b with object:=o}) h
  rw [Base,same,Base]
  have u : Support (asAct x o).move ((asCover c o).deed.funding (asCover c o).secured) ↔
      Support x.move (c.deed.funding c.secured) := by
    simp only [asCover,asAct]
    cases c.deed <;> exact Iff.rfl
  rw [u]
  simp only [asRight,asAct,Matches,Paid,posted,a.2]

def parallel (c : Cover) (r : Right) (x : Act) (t : Moment) (k : Nat) (allowed : Bool) :=
  change (asRight r (.money k)) (entry (asCover c (.money k)) (asAct x (.money k))) t allowed



theorem parallel_iff (c r x t k allowed s) (a : Aligned c r x) :
    parallel c r x t k allowed = some s ↔
    Base c r x t ∧ allowed = true ∧
    s = asShare (Cession.splitAt r x.move (min r.b.units x.raw.attributed)) (.money k) := by
  rw [parallel,legacy_iff,sameBase _ _ _ _ _ a,←split_iff]
  have obj : ∃ j, (asRight r (.money k)).b.object = .money j := ⟨k,rfl⟩
  rw [and_iff_right obj]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm




theorem comparison_iff (v c r used x t k z) (a : Aligned c r x) :
    assess v c r used x t = some z ↔
    Conditions v c r used x ∧
    z.cause = .expense (c.deed.funding c.secured) (posted x) ∧
    used + x.raw.attributed + z.free = c.cap ∧
    (parallel c r x t k true).map (fun s => asShare s r.b.object) = some z.share := by
  rw [assess_iff]
  constructor
  · rintro ⟨b,f,e,d,l⟩
    refine ⟨f,e,l,Option.map_eq_some.mpr ⟨asShare z.share (.money k),?_,?_⟩⟩
    · rw [parallel_iff _ _ _ _ _ _ _ a,Nat.min_eq_right (bounds f).2.1,(split_iff ..).mpr d]
      exact ⟨b,rfl,rfl⟩
    · rw [←(split_iff ..).mpr d]
      rfl
  · rintro ⟨f,e,l,g⟩
    obtain ⟨s,y,w⟩ := Option.map_eq_some.mp g
    obtain ⟨b,_,p⟩ := (parallel_iff _ _ _ _ _ _ _ a).mp y
    rw [p,Nat.min_eq_right (bounds f).2.1] at w
    exact ⟨b,f,e,(split_iff ..).mp w,l⟩

theorem exactComparison {v c r used x t z} (h : assess v c r used x t = some z)
    (k : Nat) (allowed : Bool) (s : Share) :
    parallel c r x t k allowed = some s ↔
      allowed = true ∧ s = asShare z.share (.money k) := by
  obtain ⟨b,f,_,d,_⟩ := (assess_iff ..).mp h
  rw [parallel_iff _ _ _ _ _ _ _ (aligned b),Nat.min_eq_right (bounds f).2.1,
    (split_iff ..).mpr d,and_iff_right b]


theorem rawComparison {v c r used x t z} (h : assess v c r used x t = some z)
    (k : Nat) (allowed : Bool) (s : Share) :
    change (asRight r (.money k))
      (original (asCover c (.money k)) (asAct x (.money k))) t allowed = some s ↔
    x.raw.delivery.time = x.move.date ∧ allowed = true ∧ s = asShare z.share (.money k) := by
  rw [original_iff]
  exact and_congr_right fun _ => exactComparison h k allowed s




theorem personalComparison {v c r used x t z i kind}
    (h : assess v c r used x t = some z) (doc : c.deed = .surety i kind) (k : Nat)
    (u : Personal.Transfer.Result) :
    Personal.Transfer.result (fund i (asCover c (.money k))
      (asRight r (.money k)) used (asAct x (.money k))) t = some u ↔
    u = Personal.Transfer.Comparison.effect (asShare z.share (.money k)) := by
  have a := (exactComparison h k true (asShare z.share (.money k))).mpr ⟨rfl,rfl⟩
  have old := ((timing (asCover c (.money k)) _ _ i kind _ _ doc used).mp a).2
  have q := permitted doc ((assess_iff ..).mp h).2.1
  have ok : Personal.Transfer.permitted (fund i (asCover c (.money k))
      (asRight r (.money k)) used (asAct x (.money k))) := q
  rw [Personal.Transfer.together,and_iff_right ok]
  change (change (asRight r (.money k)) _ t true).map _ = some u ↔ _
  rw [old]
  exact Option.some.injEq _ _ |>.to_iff |>.trans eq_comm

end Dogma.SecurityInKind
