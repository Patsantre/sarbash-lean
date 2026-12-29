import Dogma.PluralOneTerms
import Dogma.LossRationalOffset





set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.BurdenSeveral
open External.Schedule ShareBack Fraction Insolvent



structure Receipt where
  duty : File
  row : Passive.Step
  known : Moment
  proof : Evidence
  deriving DecidableEq, Repr

structure Dossier where
  r : Expense.Request
  endOf : Against.Timeline.Later.End
  cut : Moment
  seen : Moment
  receipts : List Receipt := []



def origin (r : Expense.Request) : Entry :=
  ⟨⟨Expense.duty r,Active.reasonsFor (External.group r.x.c) .payers⟩,
    r.payer,r.x.asOf,r.internal,r.expense,.ordinary⟩
def book (a : Dossier) := Against.Timeline.Later.matter (origin a.r) a.endOf

theorem unchanged (a : Dossier) :
    (book a).origin.b.file = Expense.duty a.r ∧
    (book a).origin.payer = a.r.payer ∧ (book a).origin.t = a.r.x.asOf ∧
    (book a).origin.steps = a.r.internal ∧ (book a).openFor = a.endOf.openFor ∧
    (book a).endRecord = a.endOf.closing := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def termsAt (r : Expense.Request) (c : Moment) := {r with x:={r.x with asOf:=c}}
def noPact (a : Dossier) :=
  a.r.signatures.all fun u => !Expense.active (termsAt a.r a.cut) u.deed

theorem noPact_iff (a) :
    noPact a=true ↔ ∀ d,¬ Expense.Applies (termsAt a.r a.cut) d := by
  simp only [noPact,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Expense.applicable]
  constructor
  · intro h d g
    obtain ⟨u,m,k⟩ := Expense.signed _ _ g
    exact h u m (k.symm ▸ g)
  exact fun h u _ => h u.deed



def used (a : Dossier) (e : Passive.Step) :=
  (Expense.names a.r).any fun p => decide (0 < fromStep (origin a.r) a.cut p e)
def posted (a : Dossier) := a.r.internal.filter (used a)
def attested (a : Dossier) (w : Receipt) :=
  w.duty == Expense.duty a.r && w.row.time.through w.known &&
  w.known.through a.seen && w.proof == .yes




def separateBooks (a : Dossier) :=
  let x := (termsAt a.r a.cut).x
  (External.wires x).all (fun w => w.what.units == 0 ||
    !internal (Expense.duty a.r) .payers w.what.giver w.what.recipient) &&
  a.r.internal.all (fun e => decide (e.uid ∉ External.ids x) &&
    (!e.time.through a.cut || Passive.event (origin a.r).b e == none))

def Separate (a : Dossier) :=
  (∀ w∈External.wires (termsAt a.r a.cut).x, w.what.units=0 ∨
    internal (Expense.duty a.r) .payers w.what.giver w.what.recipient=false) ∧
  ∀ e∈a.r.internal, e.uid ∉ External.ids (termsAt a.r a.cut).x ∧
    (e.time.through a.cut=false ∨ Passive.event (origin a.r).b e=none)

theorem separate_iff (a) : separateBooks a=true ↔ Separate a := by
  simp only [separateBooks,Separate,List.all_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]




def evidence (a : Dossier) :=
  a.endOf.fullLedger == .yes && separateBooks a &&
  a.r.internal.all (fun e => decide (e.uid ∉ External.ids a.r.x)) &&
  a.receipts.all (attested a) && a.receipts.map Receipt.row == posted a

structure Verified (a : Dossier) : Prop where
  complete : a.endOf.fullLedger = .yes
  ledgers : Separate a
  separate : ∀ e ∈ a.r.internal, e.uid ∉ External.ids a.r.x
  authentic : ∀ w ∈ a.receipts, w.duty = Expense.duty a.r ∧
    w.row.time.through w.known = true ∧ w.known.through a.seen = true ∧ w.proof = .yes
  same : a.receipts.map Receipt.row = posted a

theorem evidence_iff (a) : evidence a=true ↔ Verified a := by
  simp only [evidence,attested,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,separate_iff,and_assoc]
  exact ⟨fun ⟨x,l,y,z,t⟩ => ⟨x,l,y,z,t⟩,
    fun h => ⟨h.complete,h.ledgers,h.separate,h.authentic,h.same⟩⟩



def continuation (a : Dossier) :=
  let d := book a
  !Active.wholeThing (External.group a.r.x.c) &&
  noPact a && evidence a && regular d a.cut a.seen &&
  decide (remitted d a.cut * Rational.count d ≤ Rational.amount d) &&
  Windup.valid (file d a.cut (Rational.amount d)) &&
  Windup.ordinary d.endRecord a.cut a.seen d.noSpecial == .ended

def ready (a : Dossier) := Expense.standard a.r && continuation a

structure Grounds (a : Dossier) : Prop where
  ordinary : Expense.Ordinary a.r
  divisible : Active.wholeThing (External.group a.r.x.c) = false
  later : ∀ d,¬ Expense.Applies (termsAt a.r a.cut) d
  verified : Verified a
  order : regular (book a) a.cut a.seen = true
  bound : remitted (book a) a.cut * (Expense.names a.r).length ≤ (Expense.duty a.r).face
  entries : Windup.Record (file (book a) a.cut (Expense.duty a.r).face)
  closed : Windup.Closed a.endOf.closing a.cut a.seen
  ordinaryEnd : a.endOf.noSpecial = .yes

theorem ready_iff (a) : ready a=true ↔ Grounds a := by
  simp only [ready,continuation,Bool.and_eq_true,Expense.ordinary,Bool.not_eq_true',noPact_iff,
    evidence_iff,decide_eq_true_eq,Windup.records,beq_iff_eq,Windup.normal,and_assoc]
  exact ⟨fun ⟨u,v,w,x,y,z,i,j,k⟩ => ⟨u,v,w,x,y,z,i,j,k⟩,
    fun h => ⟨h.ordinary,h.divisible,h.later,h.verified,h.order,h.bound,
      h.entries,h.closed,h.ordinaryEnd⟩⟩

theorem externalPaid {a : Dossier} (h : Grounds a) :
    (∃ z, World a.r.x z) ∧ (∃ k,(Expense.duty a.r).object=.money k) ∧
    a.r.expense=.yes ∧ a.r.full=.yes ∧
    ∀ p k, External.about a.r.x.c p k=true →
      External.Schedule.balance a.r.x p k=some 0 ∧
      watch a.r.x p k (External.Portion.payer a.r.payer)=some (Expense.size a.r) :=
  ⟨present _ h.ordinary.1.1.2.2.2.2.1,h.ordinary.1.2.1,h.ordinary.1.2.2.1,
    h.ordinary.1.2.2.2.1,Expense.everyone _ h.ordinary.1.1⟩

theorem dates {a : Dossier} (h : Grounds a) :
    a.endOf.openFor ≠ a.r.payer ∧ a.endOf.openFor ∈ Expense.names a.r ∧
    a.endOf.noOtherTerms=.yes ∧ a.endOf.bankruptcy=.yes ∧
    a.r.x.asOf.earlier a.endOf.openAt=true ∧
    a.endOf.openAt.earlier a.endOf.closing.when=true ∧
    a.endOf.registry=a.endOf.closing.id ∧ a.endOf.openFor=a.endOf.closing.entity ∧
    a.endOf.closing.kind=.liquidation ∧ a.endOf.closing.when.through a.cut=true ∧
    a.cut.through a.seen=true ∧ a.endOf.closing.when.through a.endOf.closing.known=true ∧
    a.endOf.closing.known.through a.seen=true ∧ a.endOf.closing.proof=.yes := by
  obtain ⟨_,o,n,i,t,u,b,r,e,k,c,s⟩ := (facts ..).mp h.order
  obtain ⟨_,_,j,l,y,_⟩ := h.closed
  exact ⟨n,i,o,b,t,u,r,e,k,c,s,j,l,y⟩

theorem originalShare {a : Dossier} (h : Grounds a) :
    Expense.initial a.r a.endOf.openFor = some (Expense.unit a.r) ∧
    Expense.initial a.r a.r.payer = none ∧
    defaultPart (Expense.duty a.r) .payers a.r.payer = some (Expense.unit a.r) := by
  obtain ⟨_,_,_,own,ne⟩ := Expense.conserved _ h.ordinary
  exact ⟨(Expense.eligible ..).mpr ⟨h.ordinary,(dates h).2.1,(dates h).1,rfl⟩,ne,own⟩



theorem witnessed {a : Dossier} (h : Grounds a) {p e}
    (m : e ∈ a.r.internal) (v : 0 < fromStep (origin a.r) a.cut p e) :
    e.what.act = .paid p a.r.payer (Expense.duty a.r).object
      (fromStep (origin a.r) a.cut p e) ∧ e.deal=(Expense.duty a.r).deal ∧
    e.what.which=(Expense.duty a.r).key ∧ a.r.x.asOf.earlier e.time=true ∧
    e.time.through a.cut=true ∧ e.uid ∉ External.ids a.r.x ∧
    (p=a.endOf.openFor → e.time.earlier a.endOf.closing.when=true) ∧
    ∃ w∈a.receipts, w.row=e ∧ w.duty=Expense.duty a.r ∧
      e.time.through w.known=true ∧ w.known.through a.seen=true ∧ w.proof=.yes := by
  obtain ⟨act,d,k,t,c⟩ := actualSlip _ _ _ _ v
  have mem : p ∈ Expense.names a.r := by
    have f := v
    rw [fromStep,ShareBack.contribution,act] at f
    simp only [d,k,t,c,beq_self_eq_true,Bool.true_and,Bool.and_true] at f
    split at f
    · rename_i ok
      exact ((inside ..).mp ok).2.1
    contradiction
  have i : e ∈ a.receipts.map Receipt.row := by
    rw [h.verified.same]
    exact List.mem_filter.mpr ⟨m,List.any_eq_true.mpr ⟨p,mem,decide_eq_true v⟩⟩
  obtain ⟨w,u,j⟩ := List.mem_map.mp i
  obtain ⟨f,b,y,r⟩ := h.verified.authentic w u
  refine ⟨act,d,k,t,c,h.verified.separate e m,?_,w,u,j,f,j ▸ b,y,r⟩
  rintro rfl
  exact (h.entries.2.2 _ ((originOf ..).mpr ⟨e,m,v,rfl⟩)).2

theorem uniqueRow {a : Dossier} (h : Grounds a) {p q e u}
    (m : e ∈ a.r.internal) (n : u ∈ a.r.internal) (same : e.uid=u.uid)
    (v : 0 < fromStep (origin a.r) a.cut p e)
    (w : 0 < fromStep (origin a.r) a.cut q u) :
    e=u ∧ p=q := by
  have z := Trace.unique_id h.ordinary.1.2.2.2.2.1 m n same
  subst u
  exact ⟨rfl,(ShareBack.unique_account _ _ _ _ _ _ _ _ v w).2⟩

end Dogma.Plural.BurdenSeveral
