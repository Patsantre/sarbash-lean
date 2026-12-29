import Dogma.CeilingReply




set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Reply
open Review (Dates)
open Review.Parcel (before linked date credited timePaid consistent)
open Delay (payments account)

def seen (f : Input) := before f.cut f.x.paid
def received (f : Input) := credited (Delay.record f.x) f.cut f.x.paid
def within (f : Input) (w : Dates) := timePaid (Delay.record f.x) f.cut w f.x.paid



def coherent (f : Input) :=
  f.x.closed==Evidence.yes && Trace.ordered (seen f) && decide (received f ≤ f.x.request.requested) &&
    (seen f).all (fun e => !Ledger.allowed f.x.d.text f.cut e ||
      (e.what.call == f.x.request.main.demand && e.uid != f.x.request.main.demand &&
        (Desk.packets (desk f)).all (fun p => (date (Delay.record f.x) f.cut p).earlier e.time)))

def History (f : Input) : Prop :=
  f.x.closed=.yes ∧ Trace.Admissible (seen f) ∧ received f ≤ f.x.request.requested ∧
  ∀ e ∈ seen f, Ledger.allowed f.x.d.text f.cut e=true →
    e.what.call=f.x.request.main.demand ∧ e.uid≠f.x.request.main.demand ∧
    ∀ p ∈ Desk.packets (desk f), (date (Delay.record f.x) f.cut p).earlier e.time=true

theorem history_iff (f) : coherent f=true ↔ History f := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [coherent,History,Bool.and_eq_true,Trace.ordered_iff,decide_eq_true_eq,
    List.all_eq_true,imp,beq_iff_eq,bne_iff_ne,and_assoc]

theorem receipt_iff (f : Input) (e : Item Ledger.Payment) :
    e ∈ seen f ∧ linked (Delay.record f.x) f.cut e=true ↔
      e ∈ f.x.paid ∧ e.deal=f.x.d.text.id ∧ e.what.guarantor=f.x.d.text.parties.guarantor ∧
      e.what.beneficiary=f.x.d.text.parties.named ∧ e.what.asset=f.x.d.text.object ∧
      e.what.received=true ∧ f.x.d.text.issued.through e.time=true ∧
      e.time.through f.cut=true ∧ e.what.call=f.x.request.main.demand ∧ 0<e.what.units := by
  simp only [seen,before,List.mem_filter,linked,Ledger.post_iff]
  exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.2.2.2.2.2.2.1⟩,b⟩⟩

theorem monotone (f w) : within f w ≤ received f := by
  unfold within received timePaid credited
  generalize before f.cut f.x.paid=es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [Ledger.total]
    apply Nat.add_le_add _ ih
    by_cases h : linked (Delay.record f.x) f.cut e=true <;> simp [h]
    split <;> omega

inductive State where
  | expired | noDate | openPeriod | paidInTime | delay
  deriving DecidableEq, Repr



def state (f : Input) (w : Dates) : State :=
  if f.ends=.extinguished ∧ f.x.d.text.last<f.cut.day then .expired
  else if f.clock=.reviewOnly then .noDate
  else if f.x.request.requested ≤ within f w then .paidInTime
  else if w.last<f.cut.day then .delay else .openPeriod

def Survives (f : Input) := f.ends=.submitted ∨ f.cut.day≤f.x.d.text.last

theorem delay_iff (f w) : state f w=.delay ↔
    Survives f ∧ f.clock=.common ∧ within f w<f.x.request.requested ∧ w.last<f.cut.day := by
  cases h : f.ends <;> cases c : f.clock <;> simp [state,Survives,h,c] <;>
    repeat' first | split | omega | simp_all

theorem timely_iff (f w) : state f w=.paidInTime ↔
    Survives f ∧ f.clock=.common ∧ f.x.request.requested≤within f w := by
  cases h : f.ends <;> cases c : f.clock <;> simp [state,Survives,h,c] <;>
    repeat' first | split | omega | simp_all

theorem end_iff (f w) : state f w=.expired ↔
    f.ends=.extinguished ∧ f.x.d.text.last<f.cut.day := by
  unfold state
  split <;> simp_all
  repeat' first | split | simp_all

theorem noDate_iff (f w) : state f w=.noDate ↔ Survives f ∧ f.clock=.reviewOnly := by
  cases h : f.ends <;> cases c : f.clock <;> simp [state,Survives,h,c] <;>
    repeat' first | split | omega | simp_all

theorem open_iff (f w) : state f w=.openPeriod ↔
    Survives f ∧ f.clock=.common ∧ within f w<f.x.request.requested ∧ f.cut.day≤w.last := by
  cases h : f.ends <;> cases c : f.clock <;> simp [state,Survives,h,c] <;>
    repeat' first | split | omega | simp_all

structure Position where
  window : Dates
  original : Nat
  inTime : Nat
  got : Nat
  difference : Nat
  stage : State
  deriving DecidableEq, Repr

def position (f : Input) : Option Position := do
  let (w,.pay n) ← review f | none
  if coherent f then
    some ⟨w,n,within f w,received f,n-received f,state f w⟩
  else none

theorem position_iff (f w n a b k s) :
    position f=some ⟨w,n,a,b,k,s⟩ ↔
    review f=some (w,.pay n) ∧ History f ∧ within f w=a ∧ received f=b ∧
    n-b=k ∧ state f w=s := by
  rw [← history_iff]
  cases e : review f with
  | none => simp [position,e]
  | some v =>
    obtain ⟨y,d⟩ := v
    cases d <;> cases c : coherent f <;> simp [position,e,c,and_assoc]
    rintro rfl rfl
    constructor <;> rintro ⟨rfl,rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem conservation (f w n a b k s) (h : position f=some ⟨w,n,a,b,k,s⟩) :
    0<n ∧ n≤f.x.face ∧ a≤b ∧ b≤n ∧ k+b=n ∧
    k+Delay.Court.sum (payments f.x f.cut)=n ∧ (s=.paidInTime → k=0) := by
  obtain ⟨e,y,rfl,rfl,rfl,rfl⟩ := (position_iff ..).mp h
  obtain ⟨p,q,_⟩ := limit _ _ _ e
  obtain ⟨_,_,rfl⟩ := (pay_iff ..).mp e
  have u := monotone f w
  have v := y.2.2.1
  have r : Delay.Court.sum (payments f.x f.cut)=received f := Delay.Court.oneSum ..
  rw [r]
  refine ⟨p,q,u,v,by omega,by omega,?_⟩
  intro z
  have := ((timely_iff ..).mp z).2.2
  omega

structure Terms where
  data : Delay.Data
  reach : Reach
  blame : Blame
  dayClosed : Evidence

abbrev Quote := Nat × Option Nat × Option Nat



def price (f : Input) (d : Terms) (z : Position) : Option Quote :=
  match z.stage with
  | .delay => if d.dayClosed=.yes then account f.x z.window f.cut d.data d.reach d.blame else none
  | .paidInTime => some (0,none,some 0)
  | _ => none

def exposure (f : Input) (d : Terms) :=
  (position f).map (fun z => (z,price f d z))



structure Result where
  ruling : Option (Dates × Direction)
  decision : Option (Moment × Bool)
  inSequence : Bool
  actual : Option Nat
  consequence : Option (Position × Option Quote)
  deriving DecidableEq, Repr

def run (f : Input) (d : Terms) : Result :=
  ⟨review f,answer f,(answer f).isSome && consistent (Delay.record f.x) f.cut f.x.chosen f.x.paid,
    if coherent f then some (received f) else none,exposure f d⟩

theorem actual_iff (f d n) : (run f d).actual=some n ↔ History f ∧ received f=n := by
  rw [← history_iff]
  cases e : coherent f <;> simp [run,e]

theorem independent (f p d) :
    (run (replace f p) d).ruling=(run f d).ruling ∧
    (run (replace f p) d).actual=(run f d).actual ∧
    (run (replace f p) d).consequence=(run f d).consequence := ⟨rfl,rfl,rfl⟩

theorem refused (f d w) (h : review f=some (w,.refuse)) :
    (run f d).consequence=none := by simp [run,exposure,position,h]

theorem assessed (f d z c) : (run f d).consequence=some (z,c) ↔
    position f=some z ∧ price f d z=c := by
  cases e : position f with
  | none => simp [run,exposure,e]
  | some u =>
    simp [run,exposure,e]
    intro h
    rw [h]

theorem joint (f d) (z : Position) (c t decision) :
    ((run f d).ruling=some (z.window,.pay z.original) ∧
     (run f d).decision=some (t,decision) ∧ (run f d).actual=some z.got ∧
     (run f d).consequence=some (z,c)) ↔
    answer f=some (t,decision) ∧ period f=some z.window ∧ Proper (desk f) ∧
    f.x.request.requested=z.original ∧ History f ∧ within f z.window=z.inTime ∧
    received f=z.got ∧ z.original-z.got=z.difference ∧ state f z.window=z.stage ∧
    price f d z=c := by
  cases z
  rw [actual_iff,assessed,position_iff,pay_iff]
  constructor
  · rintro ⟨_,a,_,⟨⟨u,v,m⟩,y,p,q,j,r⟩,k⟩
    exact ⟨a,u,v,m,y,p,q,j,r,k⟩
  · rintro ⟨a,u,v,m,y,p,q,j,r,k⟩
    exact ⟨(pay_iff ..).mpr ⟨u,v,m⟩,a,⟨y,q⟩,⟨⟨u,v,m⟩,y,p,q,j,r⟩,k⟩

theorem delayed (f d w n a b k c) :
    (run f d).consequence=some (⟨w,n,a,b,k,.delay⟩,c) ↔
    period f=some w ∧ Proper (desk f) ∧ f.x.request.requested=n ∧
    History f ∧ within f w=a ∧ received f=b ∧ n-b=k ∧
    Survives f ∧ f.clock=.common ∧ a<n ∧ w.last<f.cut.day ∧
    (if d.dayClosed=.yes then account f.x w f.cut d.data d.reach d.blame else none)=c := by
  rw [assessed,position_iff,pay_iff,delay_iff]
  simp only [and_assoc,price]
  constructor <;> rintro ⟨u,v,rfl,h,rfl,rfl,rfl,j,l,p,g,e⟩ <;>
    exact ⟨u,v,rfl,h,rfl,rfl,rfl,j,l,p,g,e⟩

end Dogma.Guarantee.Ceiling.Reply
