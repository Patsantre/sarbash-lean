import Dogma.WholeTests
import Dogma.ThirdOffset
set_option autoImplicit false
namespace Dogma.Offset.Hearing



inductive DateRule where | sent | arrived
  deriving Repr, DecidableEq
inductive TimeRule where | active | symmetric
  deriving Repr, DecidableEq
inductive ErrorRule where | actual | justifiedBelief
  deriving Repr, DecidableEq
structure Policy where
  view : Reading := {expiry:=.author}
  checkAt : DateRule := .arrived
  mature : TimeRule := .active
  objection : ErrorRule := .actual
  deriving Repr, DecidableEq

structure File where
  d : Pair
  bornActive : Moment
  bornPassive : Moment
  canPrepay : Bool := false
  protested : Bool := false
  reasonable : Bool := false
  availableRight : Evidence := .yes

  prohibited : Bool := false
  deriving Repr, DecidableEq

def adjusted (v : Policy) (f : File) :=
  if v.mature=.symmetric then f.d else
    {f.d with passive:={f.d.passive with permittedEarly:=f.canPrepay}}
def point (v : Policy) (f : File) (arrival : Moment) :=
  if v.checkAt=.sent then f.d.notice.time else operative v.view (adjusted v f) arrival

def threshold (v : Policy) (f : File) (t : Moment) (existsRight : Bool) :=
  let d := f.d
  existsRight && !f.prohibited && !(v.objection== .justifiedBelief && f.reasonable) &&
  identified d && address v.view.parties d && sameKind d.active d.passive &&
  d.notice.what.received.any fun r =>
    let k := point v f r
    d.notice.time.through r && (operative v.view (adjusted v f) r).through t &&
      f.bornActive.through k && f.bornPassive.through k &&
      available v.view (adjusted v f) k
def Test (v : Policy) (f : File) (t : Moment) (ok : Bool) :=
  ok=true ∧ f.prohibited=false ∧ (v.objection=.justifiedBelief → f.reasonable=false) ∧
  Identified f.d ∧ Direction v.view.parties f.d ∧
  f.d.active.b.object=f.d.passive.b.object ∧
  ((∃ c, f.d.active.b.object=.money c) ∨ (∃ g, f.d.active.b.object=.thing g) ∧ f.d.active.fungible=true ∧ f.d.passive.fungible=true) ∧
  ∃ r, f.d.notice.what.received=some r ∧ f.d.notice.time.through r=true ∧
    (operative v.view (adjusted v f) r).through t=true ∧
    f.bornActive.through (point v f r)=true ∧ f.bornPassive.through (point v f r)=true ∧
    Clear v.view (adjusted v f) (point v f r)

theorem threshold_iff (v : Policy) (f : File) (t : Moment) (ok : Bool) :
    threshold v f t ok=true ↔ Test v f t ok := by
  unfold threshold Test
  cases h : f.d.notice.what.received <;>
    cases o : v.objection <;> simp [h,o,Option.any,Bool.and_eq_true,identified_iff,direction_iff,kind_iff,available_iff,and_assoc]

def verdict (v : Policy) (f : File) (t : Moment) :=
  Evidence.conclude f.availableRight.options (threshold v f t)

theorem possible (v : Policy) (f : File) (t : Moment) :
    (verdict v f t).allows true=true ↔ f.availableRight.allows true=true ∧ Test v f t true := by
  simp only [verdict,Evidence.conclude_iff,Evidence.option_iff,threshold_iff]
  constructor
  · rintro ⟨b,k,g⟩;cases g.1; exact ⟨k,g⟩
  · rintro ⟨a,b⟩;exact ⟨true,a,b⟩

theorem protest (v : Policy) (f : File) (t : Moment) (a : Bool) :
    verdict v {f with protested:=a} t=verdict v f t := rfl

theorem ordinary (r : Reading) (f : File) (t : Moment)
    (known : f.availableRight=.yes) (clear : f.prohibited=false)
    (active : ∀ d, f.bornActive.through d=true)
    (passive : ∀ d, f.bornPassive.through d=true) :
    (verdict {view:=r,mature:=.symmetric} f t).allows true=true ↔ Eligible r f.d t := by
  rw [possible]
  simp [Test,known,clear,Evidence.allows,point,adjusted,active,passive,Eligible]

def applyLimit (v : Policy) (f : File) (t : Moment) (start : Bal) :=
  match verdict v f t with
  | .yes => close start f.d.notice.what.amount
  | .no => some start
  | _ => none

theorem success (v : Policy) (f : File) (t : Moment) (x y : Bal) (h : x ≠ y) :
    applyLimit v f t x=some y ↔
    verdict v f t=.yes ∧ Consumed x y f.d.notice.what.amount := by
  cases e : verdict v f t <;> simp [applyLimit,e,h,consume_iff]
end Dogma.Offset.Hearing
