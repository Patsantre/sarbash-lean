import Dogma.OffsetMatureProof
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Offset.Register.Audit.Catalog.Presented



def cut (v : Hearing.Policy) (f : Hearing.File) (r : Moment) :=
  if v.checkAt=.sent then f.d.notice.time else r

def free (v : Reading) (d : Pair) (k : Moment) :=
  ready d.active k && d.active.bars.isEmpty && d.passive.bars.isEmpty &&
  !barred d.active k && (!barred d.passive k ||
    (v.expiry == .author && d.active.b.creditor == d.passive.b.debtor))

def conditions (v : Hearing.Policy) (f : Hearing.File) (r : Moment) :=
  let d := f.d
  let k := cut v f r
  !f.prohibited && !(v.objection == .justifiedBelief && f.reasonable) &&
    identified (LocalKey.coded f).d && address v.view.parties d &&
    sameKind d.active d.passive && d.notice.what.received == some r &&
    d.notice.time.through r && f.bornActive.through k && f.bornPassive.through k &&
    free v.view d k

def WithoutBars (v : Reading) (d : Pair) (k : Moment) :=
  (d.active.permittedEarly = true ∨ Mature k d.active.term) ∧
  d.active.bars = [] ∧ d.passive.bars = [] ∧
  (¬ ∃ e, d.active.expiry = some e ∧ e.earlier k = true) ∧
  ((¬ ∃ e, d.passive.expiry = some e ∧ e.earlier k = true) ∨
    (v.expiry = .author ∧ d.active.b.creditor = d.passive.b.debtor))

def Text (v : Hearing.Policy) (f : Hearing.File) (r : Moment) :=
  f.prohibited=false ∧ (v.objection=.justifiedBelief → f.reasonable=false) ∧
  LocalKey.Tied f.d ∧ Direction v.view.parties f.d ∧
  f.d.active.b.object=f.d.passive.b.object ∧
  ((∃ c, f.d.active.b.object=.money c) ∨ (∃ g, f.d.active.b.object=.thing g) ∧
    f.d.active.fungible=true ∧ f.d.passive.fungible=true) ∧
  f.d.notice.what.received=some r ∧ f.d.notice.time.through r=true ∧
  f.bornActive.through (cut v f r)=true ∧ f.bornPassive.through (cut v f r)=true ∧
  WithoutBars v.view f.d (cut v f r)

theorem free_iff (v d k) : free v d k=true ↔ WithoutBars v d k := by
  have nil (xs : List Stop) : xs.isEmpty=true ↔ xs=[] := by
    cases xs <;> simp [List.isEmpty]
  simp only [free,WithoutBars,ready,Bool.and_eq_true,Bool.or_eq_true,due_iff,nil,
    beq_iff_eq,← barred_iff]
  cases barred d.active k <;> cases barred d.passive k <;> simp [and_assoc]

theorem conditions_iff (v f r) : conditions v f r=true ↔ Text v f r := by
  have name : identified (LocalKey.coded f).d=true ↔ LocalKey.Tied f.d :=
    (identified_iff _).trans (LocalKey.tied_iff _)
  cases o : v.objection <;> simp [conditions,Text,o,Bool.and_eq_true,name,
    direction_iff,kind_iff,free_iff,and_assoc]


def OtherSide (v : Hearing.Policy) (f : Hearing.File) (r : Moment) :=
  (if v.mature=.symmetric then f.d.passive.permittedEarly else f.canPrepay)=true ∨
    Mature (cut v f r) f.d.passive.term

theorem other_iff (v f r) (once : v.view.early=.whenReceived)
    (receipt : f.d.notice.what.received=some r) :
    LocalKey.Admission v f r true ↔ Text v f r ∧ OtherSide v f r := by
  have whenAt : Hearing.point v f r=cut v f r := by
    simp [Hearing.point,operative,once,cut]
  have clock : operative v.view (Hearing.adjusted v f) r=r := by simp [operative,once]
  have refl : r.through r=true := by simp [Moment.through]
  have extra : Clear v.view (Hearing.adjusted v f) (cut v f r) ↔
      WithoutBars v.view f.d (cut v f r) ∧ OtherSide v f r := by
    cases m : v.mature <;>
      simp [Clear,WithoutBars,Hearing.adjusted,OtherSide,m,and_assoc,and_comm,and_left_comm]
  simp only [LocalKey.Admission,Text,receipt,Option.some.injEq,true_and,exists_eq_left',
    whenAt,clock,refl,extra,and_assoc]

theorem sameWhenDue (v f r) (once : v.view.early=.whenReceived)
    (receipt : f.d.notice.what.received=some r)
    (dueB : Mature (cut v f r) f.d.passive.term) :
    LocalKey.Admission v f r true ↔ conditions v f r=true := by
  rw [other_iff _ _ _ once receipt,conditions_iff]
  exact ⟨And.left, fun h => ⟨h, Or.inr dueB⟩⟩

end Dogma.Offset.Register.Audit.Catalog.Presented
