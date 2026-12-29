import Dogma.AstreinteBook



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Preserve

structure Matter where
  i : Incident
  deadline : Moment
  given : Option (Item Delivery)
  t : Moment
  cash : Cash
  deriving Repr,DecidableEq

def admissible (m : Matter) :=
  (m.i.kind==Breach.missing || m.i.kind==Breach.defective) &&
  (m.i.kind != Breach.missing || m.deadline.through m.i.event) &&
  m.i.event.through m.t && Trace.ordered m.cash &&
  m.cash.all (fun e => Foreign.money e.what.object && decide (0<e.what.units)) &&
  m.given.all (fun e => m.i.event.earlier e.time && m.i.debt.direct e &&
    e.what.units==m.i.debt.units && m.cash.all (fun x => x.uid != e.uid && x.time != e.time))

def Original (m : Matter) :=
  (m.i.kind=.missing ∨ m.i.kind=.defective) ∧
    (m.i.kind=.missing → m.deadline.through m.i.event=true) ∧
    m.i.event.through m.t=true ∧ Trace.Admissible m.cash ∧
    (∀ e∈m.cash, (∃ k,e.what.object=.money k) ∧ 0<e.what.units) ∧
    ∀ e,m.given=some e → m.i.event.earlier e.time=true ∧ Qualifies m.i.debt e ∧
      e.what.units=m.i.debt.units ∧ ∀ x ∈ m.cash, x.uid≠e.uid ∧ x.time≠e.time

theorem original (m) : admissible m=true ↔ Original m := by
  cases h : m.given <;> cases g : m.i.kind <;> simp [admissible,Original,h,g,Option.all,
    List.all_eq_true,Foreign.money_iff,Trace.ordered_iff,direct_iff,and_assoc]

def order (m : Matter) (s : Suit) (t : Moment) :=
  s.obligation==m.i.debt && s.due==m.deadline && m.i.event.through t && t.through m.t &&
    m.given.all (fun e => t.earlier e.time) && s.closed==none && s.completed==none

def Linked (m : Matter) (s : Suit) (t : Moment) :=
  s.obligation=m.i.debt ∧ s.due=m.deadline ∧ m.i.event.through t=true ∧ t.through m.t=true ∧
  (∀ e, m.given=some e → t.earlier e.time=true) ∧ s.closed=none ∧ s.completed=none

theorem linked (m s t) : order m s t=true ↔ Linked m s t := by
  cases h : m.given <;> simp [order,Linked,h,Option.all,and_assoc]

inductive Route where
  | ordinary
  | filed (s : Suit) (date : Moment)
  | decided (r : Record)

inductive Report where
  | ordinary
  | filed
  | decided (a : Account)
  deriving DecidableEq,Repr

def hear (p : Policy) (c : Criterion) (m : Matter) : Route → Option Report
  | .ordinary => some .ordinary
  | .filed s u =>
    if order m s u && admits p s u then some .filed else none
  | .decided r =>
    if order m r.x.case.suit r.x.case.date && m.given==r.delivered.map Receipt.e then
      (statement p c r m.t m.cash).map Report.decided
    else none

def Compatible (p : Policy) (c : Criterion) (m : Matter) : Route → Report → Prop
  | .ordinary,y => y=.ordinary
  | .filed s u,y => Linked m s u ∧ Eligible p s u ∧ y=.filed
  | .decided r,y =>
    Linked m r.x.case.suit r.x.case.date ∧ m.given=r.delivered.map Receipt.e ∧
    ∃ a,statement p c r m.t m.cash=some a ∧ y=.decided a

theorem together (p c m x y) : hear p c m x=some y ↔ Compatible p c m x y := by
  cases x with
  | ordinary => simp [hear,Compatible,eq_comm]
  | filed s u => simp [hear,Compatible,linked,admits_iff,and_assoc];intros;exact eq_comm
  | decided r =>
    cases h : statement p c r m.t m.cash <;> simp [hear,h,Compatible,linked,and_assoc]
    intros;exact eq_comm

variable {α : Type}

def join (p c) (alternatives : Matter → List α) (m : Matter) (v : Route) :=
  if admissible m then
    (hear p c m v).toList.bind (fun y => (alternatives m).map (fun x => (y,x)))
  else []

theorem paths (p c) (a : Matter → List α) (m v y x) :
    (y,x) ∈ join p c a m v ↔ Original m ∧ Compatible p c m v y ∧ x∈a m := by
  cases e : admissible m <;> cases h : hear p c m v <;>
    simp [join,e,h,←original,←together,Joint.collect,List.mem_map,and_assoc]
  exact and_comm

theorem unchanged (p c) (a : Matter → List α) (m v y x)
    (g : Compatible p c m v y) :
    (y,x) ∈ join p c a m v ↔ (Report.ordinary,x) ∈ join p c a m .ordinary := by
  simp [paths,g,show Compatible p c m .ordinary .ordinary from rfl]

theorem possible (p c) (a : Matter → List α) (m v y)
    (g : Compatible p c m v y) :
    (∃ x,(y,x) ∈ join p c a m v) ↔ Original m ∧ ∃ x,x∈a m := by
  simp only [paths,g,true_and]
  exact ⟨fun ⟨x,k,u⟩ => ⟨k,x,u⟩,fun ⟨k,x,u⟩ => ⟨x,k,u⟩⟩



def rows (p c) (a : Matter → List α) (xs : List (Matter × Route)) :=
  xs.bind fun r => (join p c a r.1 r.2).map (fun z => (r.1,z))

theorem paired (p c) (a : Matter → List α) (xs m y x) :
    (m,y,x)∈rows p c a xs ↔
      ∃ v,(m,v)∈xs ∧ Original m ∧ Compatible p c m v y ∧ x∈a m := by
  simp only [rows,Joint.collect,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,v⟩,k,b,f,g,e⟩
    change r=m at g
    subst r; subst b
    exact ⟨v,k,(paths ..).mp f⟩
  · rintro ⟨v,k,w⟩
    exact ⟨(m,v),k,(y,x),(paths ..).mpr w,rfl,rfl⟩

end Dogma.Redress.Nature.Choice.Act.Preserve
