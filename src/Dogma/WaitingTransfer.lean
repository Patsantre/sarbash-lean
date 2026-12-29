import Dogma.WaitingShare




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share
open Company Redress.Delay
open Company.Hold (Step)

def matchAt (f : File) (x : Item Delivery) (t : Moment) :=
  f.basis == .document && f.calendar.debt == f.p.bond && f.calendar.stops.isEmpty &&
  (x.time.through t == false || (plain f && personKnown f.p && f.p.time.through x.time &&
    (proposed f.p).direct x && EventKeys.distinct (x.uid :: keys f t)))

def Suitable (f : File) (x : Item Delivery) (t : Moment) :=
  f.basis = .document ∧ f.calendar.debt = f.p.bond ∧ f.calendar.stops = [] ∧
  (x.time.through t = true →
    Plain f ∧ (f.p.identified = true ∧ f.p.person = f.p.named) ∧
    f.p.time.through x.time = true ∧ Qualifies (proposed f.p) x ∧
    EventKeys.Unique (x.uid :: keys f t))

theorem matchAt_iff (f x t) : matchAt f x t = true ↔ Suitable f x t := by
  cases h : x.time.through t <;> cases c : f.calendar.stops <;>
    simp [Suitable,matchAt,List.isEmpty,c,h,plain_iff,known_iff,direct_iff,EventKeys.distinct_iff,and_assoc]

def authority (f : File) (x : Item Delivery) (sig : Bool) :=
  personKnown f.p && inForce f x.time sig

def credit (f : File) (x : Item Delivery) (t : Moment) (sig : Bool) :=
  settle f.p.bond.units (if x.time.through t && authority f x sig then x.what.units else 0)

theorem routed (f x t sig) (ok : Suitable f x t) (h : x.time.through t = true) :
    Recipient.routed .author (Company.file f.p (authority f x sig)) x [] t =
      some (credit f x t sig) := by
  obtain ⟨s,⟨_,q⟩,_,d,_⟩ := ok.2.2.2 h
  have recd : x.what.recipient = f.p.person := d.2.2.1.2.1.symm
  have other : f.p.named ≠ f.p.bond.creditor := s.1.2.1
  have pos : (proposed f.p).direct x = true := (direct_iff ..).mpr d
  unfold proposed at pos
  unfold credit
  cases authority f x sig <;>
    simp [Company.file,Recipient.routed,Recipient.atSource,Recipient.towards,Recipient.empowered,
      Recipient.Capacity.onDate,Recipient.protectedBy,Recipient.flow,Trace.ordered,h,
      recd,pos,q,other,Ne.symm other] at * <;> exact pos

def posted (f : File) (x : Item Delivery) (t : Moment) (sig : Bool) : File :=
  let a := credit f x t sig
  {f with calendar := {f.calendar with stops :=
    if a.credited = 0 then [] else [(⟨0,a.credited⟩,x.time)]}}

theorem residual (f x t sig n) :
    openAt (posted f x t sig).calendar n t = true ↔
      (credit f x t sig).credited ≤ n ∧ n < f.calendar.debt.units := by
  cases h : x.time.through t
  · simp [posted,credit,h,settle,openAt]
  · have l : t.earlier x.time = false := by
      simp only [Moment.through_iff] at h
      apply Bool.eq_false_iff.mpr
      simp only [Ne,Moment.before_iff]
      omega
    unfold posted
    dsimp only
    split <;> simp [openAt,Part.covers,l] <;> omega

structure Finding where
  money : Account
  steps : List Step
  delay : Option Bool
  deriving DecidableEq, Repr

def checkAt (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap) (n : Nat)
    (sig : Bool) (t : Moment) : Option Finding :=
  let p := posted f x t sig
  if matchAt f x t then some ⟨credit f x t sig,avail p n t,lateAt b p gs n t⟩ else none

theorem wait_iff (b f x gs n sig t y) (obs : checkAt b f x gs n sig t = some y) :
    Step.defer ∈ y.steps ↔ Fits f n t ∧ y.money.credited ≤ n ∧ Right f t := by
  unfold checkAt at obs
  dsimp only at obs
  split at obs
  · cases Option.some.inj obs
    rw [deferred,residual]
    change Fits f n t ∧ (_ ∧ _) ∧ Right f t ↔ Fits f n t ∧ _ ∧ Right f t
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.2⟩,fun h => ⟨h.1,⟨h.2.1,h.1.2.1⟩,h.2.2⟩⟩
  · contradiction

def views (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap) (n : Nat)
    (ts : List Moment) :=
  f.p.authenticSignature.options.map fun sig => (sig,ts.map (checkAt b f x gs n sig))

theorem together (b f x gs n ts sig ys) :
    (sig,ys) ∈ views b f x gs n ts ↔
      f.p.authenticSignature.allows sig = true ∧
      ts.map (checkAt b f x gs n sig) = ys := by
  simp [views,Evidence.option_iff]
  exact ⟨by rintro ⟨_,a,rfl,q⟩; exact ⟨a,q⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

end Dogma.Verification.CitizenWait.Share
