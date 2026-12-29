import Dogma.MercyLedger



set_option autoImplicit false
namespace Dogma.Mercy.Part
open Notice (Sheet measure Accounting arithmetic)

structure File where
  original : Bond
  offer : Pact
  untilAt : Moment
  rights : List Interest
  receipts : List (Item Delivery)
  full : Evidence
  deriving DecidableEq, Repr

def completeFile (f : File) (c : Moment) :=
  f.full==Evidence.yes && Trace.ordered f.receipts && f.offer.signed.through c &&
    f.offer.signed.earlier f.untilAt && decide (0<f.offer.remission ∧ f.offer.remission<f.original.units) &&
    f.receipts.all fun e => e.uid != f.offer.id && f.offer.signed.earlier e.time &&
      e.time.through c && f.original.direct e

def paid (f : File) (t : Moment) := volume f.original t f.receipts
def reached (f : File) (x : Item Delivery) :=
  x.time.through f.untilAt && decide (f.original.units-f.offer.remission≤paid f x.time)

def applies (f : File) (c : Moment) :=
  if agrees .contract f.offer f.original c f.rights then
    (Trace.initial (reached f) f.receipts).map Item.time else none

def FirstAt (f : File) (c t : Moment) :=
  Agreement .contract f.offer f.original c f.rights ∧
  (∃ x ∈ f.receipts, x.time=t) ∧ t.through f.untilAt=true ∧
  f.original.units-f.offer.remission≤paid f t ∧
  ∀ y ∈ f.receipts, y.time.through f.untilAt=true →
    f.original.units-f.offer.remission≤paid f y.time → t.through y.time=true

theorem first (f c t) (m : completeFile f c=true) : applies f c=some t ↔ FirstAt f c t := by
  have q : Trace.Admissible f.receipts := by
    simp only [completeFile,Bool.and_eq_true,Trace.ordered_iff,and_assoc] at m
    exact m.2.1
  unfold applies FirstAt
  rw [← agreement]
  split
  · rename_i h
    simp only [Option.map_eq_some',Trace.initial_iff,Trace.First,reached,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨x,⟨_,w,⟨e,k⟩,u⟩,rfl⟩
      exact ⟨h,⟨x,w,rfl⟩,e,k,fun y a b d => u y a ⟨b,d⟩⟩
    · rintro ⟨_,⟨x,w,rfl⟩,e,k,u⟩
      exact ⟨x,⟨q,w,⟨e,k⟩,fun y a j => u y a j.1 j.2⟩,rfl⟩
  · rename_i h
    simp [h]

def assess (f : File) (c : Moment) :=
  if completeFile f c then
    let t := applies f c
    let s := match t with
    | none => measure f.original.units 0 (paid f c) 0
    | some d => measure f.original.units (paid f d) (paid f c) f.offer.remission
    some (t,s)
  else none

theorem decision (f c t z) : assess f c=some (some t,z) ↔
    completeFile f c=true ∧ FirstAt f c t ∧
    Accounting f.original.units (paid f t) (paid f c) f.offer.remission z := by
  cases m : completeFile f c
  · simp [assess,m]
  rw [← first _ _ _ m]
  cases e : applies f c <;> simp [assess,m,e,← arithmetic]
  rintro rfl
  rfl

theorem absent (f c z) : assess f c=some (none,z) ↔
    completeFile f c=true ∧ (¬∃ t,FirstAt f c t) ∧
    Accounting f.original.units 0 (paid f c) 0 z := by
  cases m : completeFile f c
  · simp [assess,m]
  simp only [← first f c _ m]
  cases e : applies f c <;> simp [assess,m,e,← arithmetic]

theorem once (f c t z) (m : assess f c=some (some t,z)) :
    z.forgiven=f.original.units-paid f t ∧ z.stillDue=0 ∧
    z.forgiven+z.received=f.original.units ∧ z.received+z.excess=paid f c := by
  obtain ⟨b,⟨_,⟨e,d,rfl⟩,_,w,_⟩,a⟩ := (decision ..).mp m
  simp only [completeFile,Bool.and_eq_true,List.all_eq_true,and_assoc] at b
  have u := (b.2.2.2.2.2 e d).2.2.1
  have l : paid f e.time≤paid f c := cut_monotone _ _ _ _ u
  unfold Accounting at a
  omega
end Dogma.Mercy.Part
