import Dogma.ReceiptDuty
import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Receipt

inductive Action where | issue | handBack | explain
  deriving Repr, DecidableEq

def Need.forAct (n : Need) : Action → Bool
  | .issue => n.signed
  | .handBack => n.original
  | .explain => n.lossMark

structure Denial where
  address : Address
  act : Action
  deriving Repr, DecidableEq




structure Trail where
  debt : Bond
  paid : List (Item Delivery)
  rules : List Standard.Rule
  location : Nat
  correctTime : Bool

  cured : Option Moment
  deriving Repr, DecidableEq

structure Facts where
  scene : Scene
  ready : Bool
  statement : Option Denial
  reply : Option Reply
  trail : Trail
  deriving Repr, DecidableEq

def Facts.policy (f : Facts) := f.scene.policy
def prior (f : Facts) := volume f.trail.debt f.scene.transfer.time f.trail.paid

def linked (f : Facts) :=
  let s := f.scene
  let p := f.trail
  Trace.ordered (p.paid ++ [s.transfer]) &&
    p.paid.all (Instalments.admissible (f.policy.forDebt p.debt) ·) &&
    s.b == {p.debt with units:=p.debt.units-prior f} &&
    (s.accepted || (p.correctTime && Standard.response .alternative p.rules p.location == .yes))

def Connected (f : Facts) :=
  let s := f.scene
  let p := f.trail
  Trace.Admissible (p.paid ++ [s.transfer]) ∧
    (∀ y ∈ p.paid, (Qualifies p.debt y ∧ y.what.units=p.debt.units) ∨
      Instalments.Divisible (f.policy.forDebt p.debt) y) ∧
    s.b={p.debt with units:=p.debt.units-prior f} ∧
    (s.accepted=true ∨ p.correctTime=true ∧ Standard.Allowed .alternative p.rules p.location)

theorem linked_iff (f) : linked f=true ↔ Connected f := by
  simp [linked,Connected,Trace.ordered_iff,List.all_eq_true,Instalments.admissible_iff,
    Instalments.Policy.forDebt,Standard.correct_iff,and_assoc]

def curedBy (s : Scene) (r : Reply) : Action → Bool
  | .handBack => physical s r
  | .issue => (fulfilled s r).signed
  | .explain => (fulfilled s r).lossMark

def missing (f : Facts) (m : Mode) (a : Action) :=
  (expect f.scene m).forAct a && !(f.reply.any (fun r => curedBy f.scene r a))



def scope (f : Facts) :=
  if f.scene.accepted then
    Instalments.admissible (f.policy.forDebt f.scene.b) f.scene.transfer
  else Instalments.mustTake f.policy f.scene.b f.scene.transfer

def Supported (f : Facts) :=
  let s := f.scene
  if s.accepted then
    (Qualifies s.b s.transfer ∧ s.transfer.what.units = s.b.units) ∨
      Instalments.Divisible (f.policy.forDebt s.b) s.transfer
  else Instalments.Due f.policy s.b s.transfer

theorem scope_iff (f) : scope f = true ↔ Supported f := by
  cases a : f.scene.accepted <;>
    simp [scope,Supported,a,Instalments.admissible_iff,Instalments.must_iff,Instalments.Policy.forDebt]

def refused (f : Facts) (m : Mode) :=
  f.scene.proper && scope f && linked f && f.trail.cured.all (f.scene.cut.earlier ·) && f.statement.any fun z =>
    addressed f.scene z.address && missing f m z.act

def Denied (f : Facts) (m : Mode) :=
  Fit f.scene ∧ Supported f ∧ Connected f ∧
    (∀ d, f.trail.cured=some d → f.scene.cut.earlier d=true) ∧ ∃ z, f.statement = some z ∧ Directed f.scene z.address ∧
    (expect f.scene m).forAct z.act = true ∧
      ∀ r, f.reply = some r → curedBy f.scene r z.act = false

theorem noRefusal (f m z r) (st : f.statement=some z) (what : z.act=.handBack)
    (answer : f.reply=some r) (back : physical f.scene r=true) : refused f m=false := by
  simp [refused,st,missing,answer,what,curedBy,back,Option.any]

theorem refused_iff (f : Facts) (m : Mode) : refused f m = true ↔ Denied f m := by
  unfold refused Denied missing
  have rem : f.trail.cured.all (f.scene.cut.earlier ·)=true ↔
      ∀ d, f.trail.cured=some d → f.scene.cut.earlier d=true := by
    cases f.trail.cured <;> simp [Option.all]
  cases f.statement <;> cases f.reply <;>
    simp [proper_iff,scope_iff,linked_iff,Option.any,addressed_iff,rem,and_assoc]

inductive Cause where | special | general
  deriving Repr, DecidableEq

def late (f : Facts) (m : Mode) (c : Cause) :=
  refused f m && (c == .special || f.ready || f.scene.accepted)

theorem late_iff (f : Facts) (m : Mode) (c : Cause) :
    late f m c = true ↔ Denied f m ∧
      (c = .special ∨ f.ready = true ∨ f.scene.accepted = true) := by
  simp [late,refused_iff,or_assoc]

def hold (f : Facts) (m : Mode) :=
  if refused f m && f.ready && !f.scene.accepted then some f.scene.transfer.what.units
  else none

theorem hold_iff (f : Facts) (m : Mode) (n : Nat) :
    hold f m = some n ↔ Denied f m ∧ f.ready = true ∧ f.scene.accepted = false ∧
      f.scene.transfer.what.units = n := by
  simp only [hold,← refused_iff]
  split <;> simp_all [and_assoc]

theorem afterCure (f m c d) (report : f.trail.cured=some d) (elapsed : d.through f.scene.cut=true) :
    refused f m = false ∧ late f m c = false ∧ hold f m=none := by
  have e : f.scene.cut.earlier d=false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at elapsed
    omega
  simp [refused,late,hold,report,e,Option.all]

theorem holdPart (f m n) (h : hold f m = some n) :
    Instalments.Due f.policy f.scene.b f.scene.transfer := by
  obtain ⟨⟨_,z,_⟩,_,a,_⟩ := (hold_iff ..).mp h
  simpa only [Supported,a,Bool.false_eq_true,if_false] using z

theorem safe_delay (f : Facts) (m : Mode) (n : Nat) (c : Cause)
    (h : hold f m = some n) : late f m c = true ∧ 0 < n ∧ n ≤ f.scene.b.units := by
  obtain ⟨d,r,_,e⟩ := (hold_iff f m n).mp h
  exact ⟨(late_iff f m c).mpr ⟨d,.inr (.inl r)⟩, e ▸ d.1.1.2.2.2,e ▸ d.1.2.2.1⟩

def after (s : Scene) :=
  balance s.b s.cut (if s.accepted && possible s then [s.transfer] else [])

theorem no_revival (s : Scene) (h : Fit s) (a : s.accepted = true) (w : possible s = true) :
    (after s).openAmount = s.b.units - s.transfer.what.units := by
  simp [after,a,w,balance,settle,volume,(direct_iff s.b s.transfer).mpr h.1,h.2.2.2]

theorem sameAmount (s : Scene) (site : Nat) :
    after s = Instalments.actual (s.policy.forDebt s.b) ⟨s.transfer,site,s.accepted⟩ s.cut := rfl

theorem excluded (s : Scene) (m : Mode) (h : possible s=false) :
    due s m=none ∧ (after s).openAmount=s.b.units := by
  simp [due,after,h,balance,settle,volume]

theorem held (f : Facts) (m : Mode) (n : Nat) (h : hold f m = some n) :
    (after f.scene).openAmount = f.scene.b.units := by
  obtain ⟨_,_,a,_⟩ := (hold_iff f m n).mp h
  simp [after,a,balance,settle,volume]

end Dogma.Receipt
