import Dogma.ImpedimentJoin
set_option autoImplicit false
namespace Dogma.Edict
open Redress.Delay (Part)



inductive Authority where | state | municipality | privateActor
  deriving Repr, DecidableEq
structure Issuer where
  power : Authority
  organ : Person
  treasury : Person
  deriving Repr, DecidableEq

structure Order where
  id : Key
  fromWho : Issuer
  target : Bond
  scope : Part
  issued : Moment
  starts : Moment
  binding : Bool
  territory : Key
  regulated : Key
  challenged : Bool
  deriving Repr, DecidableEq



structure Way where
  action : Impediment.Route
  area : Key
  work : Key
  promised : Bool
  deriving Repr, DecidableEq
def physical (b : Bond) (x : Way) := x.promised && Impediment.fits b false x.action
def bars (g : Order) (x : Way) := g.territory==x.area && g.regulated==x.work

def noExit (b : Bond) (g : Order) (xs : List Way) :=
  xs.any (physical b) && !(xs.any fun x => physical b x && !bars g x)

theorem routes (b g xs) :
    noExit b g xs=true ↔
    (∃ x ∈ xs, x.promised=true ∧ Impediment.Meets b false x.action) ∧
    ∀ x ∈ xs, x.promised=true → Impediment.Meets b false x.action →
      g.territory=x.area ∧ g.regulated=x.work := by
  have h (x : Way) : physical b x=true ↔ x.promised=true ∧ Impediment.Meets b false x.action := by
    simp only [physical,Bool.and_eq_true,Impediment.means]
  simp only [noExit,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,h]
  apply and_congr Iff.rfl
  rw [←Bool.not_eq_true,List.any_eq_true]
  simp only [Bool.and_eq_true,h,Bool.not_eq_true',not_exists,not_and,and_imp]
  simp [bars]

inductive Force where | inForce | waitForCourt
  deriving Repr, DecidableEq

def valid (g : Order) :=
  g.fromWho.power != .privateActor && g.issued.through g.starts && g.scope.fits g.target.units

def reaches (v : Force) (b : Bond) (g : Order) (xs : List Way) (t : Moment) :=
  valid g && g.binding && g.target==b && g.starts.through t && noExit b g xs &&
    (v== .inForce || !g.challenged)

def PublicBar (v : Force) (b : Bond) (g : Order) (xs : List Way) (t : Moment) :=
  g.fromWho.power≠.privateActor ∧ g.issued.through g.starts=true ∧
    g.scope.lo<g.scope.hi ∧ g.scope.hi≤b.units ∧ g.binding=true ∧ g.target=b ∧
    g.starts.through t=true ∧ noExit b g xs=true ∧ (v=.inForce ∨ g.challenged=false)

theorem reach (v b g xs t) : reaches v b g xs t=true ↔ PublicBar v b g xs t := by
  by_cases h : g.target=b <;> simp [reaches,PublicBar,valid,Part.fits,h,and_assoc]

inductive Fault where | act | omission deriving Repr, DecidableEq
structure Trigger where
  conduct : Fault
  person : Person
  concerns : Key
  date : Moment
  wrongful : Bool
  causedIssuance : Bool
  deriving Repr, DecidableEq

inductive Author where | debtor | anyone
  deriving Repr, DecidableEq

def causes (v : Author) (g : Order) (u : Trigger) :=
  (v== .anyone || u.person==g.target.debtor) && u.concerns==g.id && u.date.earlier g.issued &&
  u.wrongful && u.causedIssuance

def Responsible (v : Author) (g : Order) (u : Trigger) :=
  (v=.anyone ∨ u.person=g.target.debtor) ∧ u.concerns=g.id ∧ u.date.earlier g.issued=true ∧
  u.wrongful=true ∧ u.causedIssuance=true

theorem source (v g) (xs : List Trigger) :
    xs.any (causes v g)=true ↔ ∃ u ∈ xs, Responsible v g u := by
  simp [List.any_eq_true,causes,Responsible,and_assoc]

inductive Status where
  | unaffected | retained | ceased | restored | remains | excepted | refused
  deriving Repr, DecidableEq

def ongoing (v : Force) (a : Author) (b : Bond) (g : Order) (xs : List Way)
    (why : List Trigger) (t : Moment) :=
  if !reaches v b g xs t then Status.unaffected else
  if why.any (causes a g) then .retained else .ceased

theorem debtorCause (v a b g xs why t) :
    ongoing v a b g xs why t=.retained ↔ PublicBar v b g xs t ∧
      ∃ u ∈ why, Responsible a g u := by
  rw [←reach,←source];cases h : reaches v b g xs t <;> cases k : why.any (causes a g) <;>
    simp [ongoing,h,k]

theorem external (v a b g xs why t) :
    ongoing v a b g xs why t=.ceased ↔ PublicBar v b g xs t ∧
      ¬∃ u ∈ why, Responsible a g u := by
  rw [←reach,←source];cases h : reaches v b g xs t <;> cases k : why.any (causes a g) <;>
    simp [ongoing,h,k]

def Status.legal : Status → Bool
  | .ceased | .excepted | .refused => false
  | _ => true
def Status.canShip : Status → Bool
  | .unaffected | .restored | .remains => true
  | _ => false

theorem lawful (s : Status) (h : s.canShip=true) : s.legal=true := by cases s <;> simp_all [Status.canShip,Status.legal]

theorem noPerformance (v a b g xs why t) :
    (ongoing v a b g xs why t).canShip=false ↔ PublicBar v b g xs t := by
  rw [←reach];cases h : reaches v b g xs t <;> cases k : why.any (causes a g) <;>
    simp [ongoing,h,k,Status.canShip]
end Dogma.Edict
