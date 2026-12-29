import Dogma.CommonInstallment
import Dogma.Recipient



set_option autoImplicit false
namespace Dogma.CommonFrame.Installment.Agent
open Standard

abbrev Mandates := List Recipient.Mandate

def file (a : Relation) (x : Demand) (ms : Mandates) : Recipient.File :=
  ⟨along a x.against x.byWhom,ms,[],true⟩

def offeredAt (a : Relation) (x : Demand) (ms : Mandates) (c : Moment) (e : Quality.Event) :=
  describes a x && (Recipient.towards (file a x ms) e.act).direct e.act &&
    decide (e.act.what.units≤a.file.face) && e.act.time.through c

def Related (a : Relation) (x : Demand) (c : Moment) (e : Quality.Event) :=
  Describes a x ∧ e.act.deal=a.file.deal ∧ e.act.what.forKey=a.file.key ∧
    x.against=e.act.what.giver ∧ a.mode=.doAct ∧ a.file.object=e.act.what.object ∧
    0<e.act.what.units ∧ e.act.what.units≤a.file.face ∧ e.act.time.through c=true

theorem identifies (a x ms c e) : offeredAt a x ms c e=true ↔ Related a x c e := by
  simp only [offeredAt,Related,Bool.and_eq_true,describes_iff,direct_iff,Qualifies,Owes,
    file,Recipient.towards,along,Plural.File.route,and_assoc,eq_self_iff_true,true_and,
    decide_eq_true_eq]

structure Entry where
  actual : Person
  authorised : Bool
  protectedAtDelivery : Bool
  account : ReadingAt
  deriving Repr, DecidableEq

def enter (a : Relation) (x : Demand) (ms : Mandates) (u : Recipient.Reading)
    (v : Reading) (ps : List Rule) (w : Interval) (c : Moment) (e : Quality.Event) :
    Option Entry :=
  let f := file a x ms
  let good := Recipient.atSource u f e.act
  if offeredAt a x ms c e then
    some ⟨e.act.what.recipient,Recipient.arrives f e.act,good,
      ⟨e.act.time,e.place,w.first.through e.act.time && e.act.time.through w.last,
        response v ps e.place,e.received,e.act.what.units,
        if e.received && good then a.file.face-e.act.what.units else a.file.face⟩⟩
  else none

def Meaning (a : Relation) (x : Demand) (ms : Mandates) (u : Recipient.Reading)
    (v : Reading) (ps : List Rule) (w : Interval) (c : Moment) (e : Quality.Event)
    (z : Entry) :=
  Related a x c e ∧
  (z.authorised=true ↔ Recipient.Attained (file a x ms) e.act) ∧
  (z.protectedAtDelivery=true ↔ Recipient.Protected u (file a x ms) e.act) ∧
  z.actual=e.act.what.recipient ∧
  z.account=⟨e.act.time,e.place,w.first.through e.act.time && e.act.time.through w.last,
    response v ps e.place,e.received,e.act.what.units,
    if e.received && z.protectedAtDelivery then a.file.face-e.act.what.units else a.file.face⟩

theorem meaning (a x ms u v ps w c e z) :
    enter a x ms u v ps w c e=some z ↔ Meaning a x ms u v ps w c e z := by
  constructor
  · intro h
    unfold enter at h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      exact ⟨(identifies ..).mp ok,Recipient.arrives_iff ..,Recipient.source_iff ..,rfl,rfl⟩
    · contradiction
  · rintro ⟨m,h,g,r,s⟩
    rw [←Recipient.arrives_iff] at h
    rw [←Recipient.source_iff] at g
    have i : z.authorised = Recipient.arrives (file a x ms) e.act := Bool.eq_iff_iff.mpr h
    have j : z.protectedAtDelivery = Recipient.atSource u (file a x ms) e.act :=
      Bool.eq_iff_iff.mpr g
    simp only [enter,(identifies ..).mpr m,if_true]
    rw [←i,←j,←r,←s]

theorem receives (a x ms u v ps w c e z)
    (h : enter a x ms u v ps w c e=some z) (got : e.received=true) :
    ∃ q, Recipient.routed u (file a x ms) e.act [] c=some q ∧
      q.openAmount=z.account.left ∧ q.extra=0 := by
  have m := (meaning ..).mp h
  have r := (Bool.and_eq_true ..).mp ((identifies a x ms c e).mpr m.1)
  obtain ⟨s,l⟩ := (Bool.and_eq_true ..).mp r.1
  have d := ((Bool.and_eq_true ..).mp s).2
  have lim := of_decide_eq_true l
  have g := m.2.2.1
  rw [←Recipient.source_iff] at g
  have j := Bool.eq_iff_iff.mpr g
  rw [m.2.2.2.2,j]
  have units : (file a x ms).bond.units=a.file.face := rfl
  cases good : Recipient.atSource u (file a x ms) e.act <;>
    simp [Recipient.routed,d,Trace.ordered,Recipient.flow,r.2,good,got,settle,
      units,Nat.sub_eq_zero_of_le lim]

theorem personal (a x ms u v ps w c e) (r : e.act.what.recipient=x.byWhom) :
    (enter a x ms u v ps w c e).map Entry.account = read a x v ps w c e := by
  have ok : Recipient.atSource u (file a x ms) e.act=true :=
    (Recipient.source_iff ..).mpr (Or.inl r)
  have eq : offeredAt a x ms c e=bound a x c e := by
    rw [Bool.eq_iff_iff,identifies,belongs]
    simp [Related,Fits,r]
  cases h : bound a x c e with
  | false => simp [enter,eq,h,read]
  | true =>
    have z := (result a x v ps w c e _).mpr ⟨(belongs ..).mp h,rfl⟩
    simp [enter,eq,h,z,ok]

theorem indifferent (a g x ms u v ps w c e) :
    enter (based a g) x ms u v ps w c e=enter a x ms u v ps w c e := by
  have same : Recipient.atSource u (file (based a g) x ms) e.act =
      Recipient.atSource u (file a x ms) e.act := rfl
  have authorised : Recipient.arrives (file (based a g) x ms) e.act =
      Recipient.arrives (file a x ms) e.act := rfl
  have ok : offeredAt (based a g) x ms c e=offeredAt a x ms c e := rfl
  simp only [enter,same,authorised,ok]
  rfl
end Dogma.CommonFrame.Installment.Agent
