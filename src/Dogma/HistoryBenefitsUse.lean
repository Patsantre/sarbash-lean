import Dogma.HistoryBenefits







set_option autoImplicit false
namespace Dogma.Personal.Transfer.HistoryBenefits
open Collateral (Case Sale Scope)
open Obligations.Penalty (Selected)

def responsibility (f : Redress.Fault.File) (t : Moment) :=
  Redress.Fault.liable (Redress.Fault.resolve .business .text f t)



def incident (s : Share) (f : Redress.Fault.File) :=
  {f with breach:={f.breach with debt:=s.right.successor}}

def Later (z : Result) (f : Redress.Fault.File) (b : Case) : Prop :=
  f.breach.debt=b.payment.primary.b ∧ f.breach.kind=.missing ∧
  z.terms.due.earlier f.breach.event=true ∧ z.date.earlier f.breach.event=true ∧
  f.breach.event.through b.cut=true

instance (z f t) : Decidable (Later z f t) := by unfold Later; infer_instance



def assess (s : Share) (f : Redress.Fault.File) (b : Case) : Option Nat :=
  match s.delay with
  | none => some 0
  | some v =>
    if Later s.right f b ∧ v.tariff.fine=0 ∧ v.tariff.totalCap=none then
      match responsibility (incident s f) b.cut with
      | .no => some 0
      | .yes => some (v.tariff.scaledAt s.right.successor.units)
      | _ => none
    else none

def Accrued (s : Share) (f : Redress.Fault.File) (b : Case) (n : Nat) : Prop :=
  match s.delay with
  | none => n=0
  | some v =>
    Later s.right f b ∧ v.tariff.fine=0 ∧ v.tariff.totalCap=none ∧
    ((responsibility (incident s f) b.cut=.yes ∧ n=v.tariff.dailyBps*s.right.successor.units) ∨
      (responsibility (incident s f) b.cut=.no ∧ n=0))

theorem assess_iff (s f b n) : assess s f b=some n ↔ Accrued s f b n := by
  cases h : s.delay with
  | none => simp [assess,Accrued,h,eq_comm]
  | some v =>
    simp only [assess,Accrued,h]
    split
    · next k =>
      have cost : v.tariff.scaledAt s.right.successor.units =
          v.tariff.dailyBps*s.right.successor.units := by
        obtain ⟨_,a,b⟩ := k
        simp [Obligations.Penalty.Tariff.scaledAt,a,b,Nat.mul_comm]
      cases responsibility (incident s f) b.cut <;> simp [k.1,k.2.1,k.2.2,cost,eq_comm]
    · next k => simp [←and_assoc,k]



theorem linear {b m s v} (ok : acquire b m=some s) (tariff : s.delay=some v)
    (f n) (bill : assess s f b=some n) (fault : responsibility (incident s f) b.cut=.yes) :
    n=v.tariff.dailyBps*b.payment.paid.attributed ∧
    n+v.tariff.dailyBps*s.right.held=v.tariff.scaledAt b.payment.primary.b.units := by
  have a := (assess_iff ..).mp bill
  simp [Accrued,tariff,fault] at a
  obtain ⟨e,_,_,sum,_⟩ := extent_of ok
  obtain ⟨_,fine,cap,eq⟩ := a
  rw [eq,←sum,Nat.add_comm s.right.held]
  simp [Obligations.Penalty.Tariff.scaledAt,fine,cap,e,Nat.add_mul,Nat.mul_add,Nat.mul_comm]



def Harmless (held pool due x : Nat) :=
  x≤due ∧ x≤pool ∧ min (held*10000) (pool-x)=min (held*10000) pool

def available (held pool due : Nat) := min due (pool-held*10000)

theorem use_iff (held pool due x) :
    x≤available held pool due ↔ Harmless held pool due x := by
  unfold available Harmless
  omega

def Maximum (held pool due top : Nat) :=
  Harmless held pool due top ∧ ∀ x, Harmless held pool due x → x≤top

theorem maximum_iff (held pool due top) :
    available held pool due=top ↔ Maximum held pool due top := by
  simp only [Maximum,←use_iff]
  exact ⟨fun e => by subst top; exact ⟨Nat.le_refl _,fun _ p => p⟩,
    fun h => Nat.le_antisymm (h.2 _ (Nat.le_refl _)) h.1⟩

theorem use_positive (held pool due) :
    0<available held pool due ↔ 0<due ∧ held*10000<pool := by
  unfold available
  omega




def waitForPayment (held pool due : Nat) :=
  if held=0 then min due pool else 0

theorem wait_iff (held pool due x) :
    x≤waitForPayment held pool due ↔ Harmless held pool due x ∧ (0<x → held=0) := by
  rw [←use_iff]
  unfold waitForPayment available
  split <;> omega

theorem stricter_iff (held pool due) :
    waitForPayment held pool due<available held pool due ↔
    0<held ∧ 0<due ∧ held*10000<pool := by
  unfold waitForPayment available
  split <;> omega



def recovery (b : Case) (m : Material) (f : Redress.Fault.File) (cash : Nat) :=
  (acquire b m).bind fun s =>
    (assess s f b).map (fun n => (s,n,available s.right.held cash n))

theorem recovery_iff (b m f cash s n top) : recovery b m f cash=some (s,n,top) ↔
    Acquired b m s ∧ Accrued s f b n ∧ Maximum s.right.held cash n top := by
  simp [recovery,Option.bind_eq_some,←acquire_iff,←assess_iff,←maximum_iff]
  constructor
  · rintro ⟨_,a,_,e,rfl,rfl,u⟩; exact ⟨a,e,u⟩
  · rintro ⟨a,e,u⟩; exact ⟨_,a,_,e,rfl,rfl,u⟩



structure Market where
  lien : Pledge
  coverage : Nat
  proceeds : Nat
  cashScaled : Nat

def Market.scope (g : Market) : Scope := ⟨g.lien,g.coverage,none⟩

structure Report where
  share : Share
  sale : Sale
  accrued : Nat
  before : Nat
  after : Nat
  deriving DecidableEq



def reports (b : Case) (m : Material) (f : Redress.Fault.File) (g : Market) : List Report :=
  match acquire b m with
  | none => []
  | some s =>
    match assess s f b with
    | none => []
    | some n =>
      (Collateral.quotes b g.scope .allClaims g.proceeds).map fun r =>
        ⟨s,r,n,available s.right.held g.cashScaled n,
          available (s.right.held-r.toOld) g.cashScaled n⟩

def Outcome (b : Case) (m : Material) (f : Redress.Fault.File) (g : Market) (y : Report) : Prop :=
  Acquired b m y.share ∧ Accrued y.share f b y.accrued ∧
  g.lien.provider≠b.payment.i.surety ∧ g.lien.provider≠b.payment.primary.b.creditor ∧
  Collateral.Covered y.share.right g.scope y.sale.interest ∧
  Collateral.Feasible .allClaims y.share.right g.proceeds y.sale ∧
  Maximum y.share.right.held g.cashScaled y.accrued y.before ∧
  Maximum (y.share.right.held-y.sale.toOld) g.cashScaled y.accrued y.after

theorem allocation {b m s} (h : acquire b m=some s) (g : Market) (r : Sale) :
    r ∈ Collateral.quotes b g.scope .allClaims g.proceeds ↔
    g.lien.provider≠b.payment.i.surety ∧ g.lien.provider≠b.payment.primary.b.creditor ∧
    Collateral.Covered s.right g.scope r.interest ∧
    Collateral.Feasible .allClaims s.right g.proceeds r := by
  obtain ⟨c,p,_⟩ := (acquire_iff ..).mp h
  rw [Collateral.quoted]
  simp only [(shift_iff ..).mpr p,Option.some.injEq,exists_eq_left',c.2.2.2.2,
    true_and,Collateral.other_iff,and_assoc]
  rfl

theorem reports_iff (b m f g y) : y ∈ reports b m f g ↔ Outcome b m f g y := by
  unfold Outcome
  rw [←acquire_iff,←assess_iff,←maximum_iff,←maximum_iff]
  constructor
  · intro u
    unfold reports at u
    split at u
    · cases u
    · next s a =>
      split at u
      · cases u
      · next n e =>
        obtain ⟨r,q,rfl⟩ := List.mem_map.mp u
        obtain ⟨p,d,l,k⟩ := (allocation a g r).mp q
        exact ⟨a,e,p,d,l,k,rfl,rfl⟩
  · rintro ⟨a,e,p,d,l,k,i,j⟩
    simp only [reports,a,e]
    refine List.mem_map.mpr ⟨y.sale,(allocation a g y.sale).mpr ⟨p,d,l,k⟩,?_⟩
    dsimp only
    rw [i,j]

theorem protection {b m f g y} (ok : y ∈ reports b m f g) :
    y.sale.toOld≤y.share.right.held ∧ y.sale.toNew≤b.payment.paid.attributed ∧
    y.sale.toNew+y.sale.toOld≤g.coverage ∧
    y.sale.toOld+y.sale.toNew+y.sale.unused=g.proceeds ∧
    (0<y.sale.toNew → y.sale.toOld=y.share.right.held) ∧
    y.before≤y.after ∧ y.after≤y.accrued ∧
    (∀ x, x≤y.before ↔ Harmless y.share.right.held g.cashScaled y.accrued x) ∧
    (∀ x, x≤y.after ↔ Harmless (y.share.right.held-y.sale.toOld) g.cashScaled y.accrued x) := by
  obtain ⟨h,_,_,_,c,v,i,j⟩ := (reports_iff ..).mp ok
  obtain ⟨_,_,old,new,total,_⟩ := c
  obtain ⟨o,p,sum,_,guard,_⟩ := v
  have lim := (extent_of ((acquire_iff ..).mpr h)).1
  change y.sale.interest.old+y.sale.interest.fresh=g.coverage at total
  specialize guard rfl
  rw [←(maximum_iff ..).mpr i,←(maximum_iff ..).mpr j]
  refine ⟨by omega,by omega,by omega,sum,by omega,?_,Nat.min_le_left ..,
    fun _ => use_iff ..,fun _ => use_iff ..⟩
  unfold available
  omega



theorem possible_iff (b m f g) :
    (∃ y, y ∈ reports b m f g) ↔
    (∃ s n, Acquired b m s ∧ Accrued s f b n) ∧
    g.lien.provider≠b.payment.i.surety ∧ g.lien.provider≠b.payment.primary.b.creditor ∧
    b.payment.primary.terms.security=some g.lien.id ∧ b.payment.primary.b.key=g.lien.secured ∧
    g.coverage≤b.payment.primary.b.units := by
  constructor
  · rintro ⟨y,q⟩
    obtain ⟨a,k,p,d,⟨id,key,u,w,total,_⟩,_⟩ := (reports_iff ..).mp q
    obtain ⟨_,_,_,sum,eq,terms,_⟩ := a.2.1
    rw [terms] at id
    rw [eq] at key w
    change y.sale.interest.old+y.sale.interest.fresh=g.coverage at total
    change y.sale.interest.fresh≤b.payment.paid.attributed at w
    exact ⟨⟨_,_,a,k⟩,p,d,id,key,by omega⟩
  · rintro ⟨⟨s,n,a,k⟩,p,d,id,key,bound⟩
    obtain ⟨_,_,_,sum,eq,terms,_⟩ := a.2.1
    have existsShare : ∃ i, i ∈ Collateral.interests s.right g.scope := by
      rw [Collateral.possible,terms,eq]
      exact ⟨id,key,by rw [←sum] at bound; exact bound,by intro x h; cases h⟩
    obtain ⟨i,u⟩ := existsShare
    let r := Collateral.distribute .allClaims s.right g.proceeds i
    refine ⟨⟨s,r,n,available s.right.held g.cashScaled n,
        available (s.right.held-r.toOld) g.cashScaled n⟩,(reports_iff ..).mpr ?_⟩
    exact ⟨a,k,p,d,(Collateral.extent_iff ..).mp u,(Collateral.distribution ..).mp rfl,
      (maximum_iff ..).mp rfl,(maximum_iff ..).mp rfl⟩

theorem release {b m f g y} (ok : y ∈ reports b m f g) :
    recovery b m f g.cashScaled=some (y.share,y.accrued,y.before) ∧
    (0<y.before ↔ 0<y.accrued ∧
      (b.payment.primary.b.units-b.payment.paid.attributed)*10000<g.cashScaled) ∧
    (0<y.after ↔ 0<y.accrued ∧
      (y.share.right.held-y.sale.toOld)*10000<g.cashScaled) ∧
    (y.sale.toOld=y.share.right.held → y.after=min y.accrued g.cashScaled) := by
  obtain ⟨a,k,_,_,_,_,i,j⟩ := (reports_iff ..).mp ok
  have sum := a.2.1.2.2.2.1
  have diff : b.payment.primary.b.units-b.payment.paid.attributed=y.share.right.held := by omega
  refine ⟨(recovery_iff ..).mpr ⟨a,k,i⟩,?_⟩
  rw [←(maximum_iff ..).mpr i,←(maximum_iff ..).mpr j,diff,use_positive,use_positive]
  exact ⟨Iff.rfl,Iff.rfl,fun h => by simp [available,h]⟩



theorem threshold {b m f g y} (ok : y ∈ reports b m f g)
    (all : g.coverage=b.payment.primary.b.units) :
    y.sale.interest.fresh=b.payment.paid.attributed ∧
    y.sale.toOld=min g.proceeds y.share.right.held ∧
    y.sale.toNew=min (g.proceeds-y.share.right.held) b.payment.paid.attributed ∧
    (0<y.sale.toNew ↔ y.share.right.held<g.proceeds) := by
  obtain ⟨h,_,_,_,c,v,_⟩ := (reports_iff ..).mp ok
  obtain ⟨units,pos,_,sum,_⟩ := extent_of ((acquire_iff ..).mpr h)
  have total : g.scope.maximum=y.share.right.held+y.share.right.successor.units := all.trans sum.symm
  obtain ⟨k,p,_⟩ := Collateral.fullCover _ _ _ ((Collateral.extent_iff ..).mpr c) total
  obtain ⟨o,n,d,j,r,u⟩ := v
  specialize r rfl
  omega


def run (h : Wire) (m : Material) (f : Redress.Fault.File) (g : Market) :=
  match check h with
  | none => []
  | some w => (reports (book h w) m f g).map (fun y => (w,y))

theorem run_iff (h m f g w y) : (w,y) ∈ run h m f g ↔
    h.debt.component=.principal ∧
    Single.process h.cover h.debt h.terms h.demand h.cut h.receipt=some (w,y.share.right) ∧
    Outcome (book h w) m f g y := by
  have step : (w,y) ∈ run h m f g ↔ check h=some w ∧ Outcome (book h w) m f g y := by
    cases c : check h with
    | none => simp [run,c]
    | some v =>
      simp [run,c,reports_iff]
      constructor
      · rintro ⟨a,rfl⟩; exact ⟨rfl,a⟩
      · rintro ⟨rfl,a⟩; exact ⟨a,rfl⟩
  rw [step]
  constructor
  · rintro ⟨cw,o⟩
    have a : fromWire h m=some (w,y.share) := by
      simp [fromWire,cw,(acquire_iff ..).mpr o.1]
    exact ⟨((wire_iff ..).mp a).1,((wire_iff ..).mp a).2.1,o⟩
  · rintro ⟨p,e,o⟩
    obtain ⟨t,u,_⟩ := (Single.trace ..).mp e
    exact ⟨(check_iff ..).mpr ⟨p,t,u⟩,o⟩

end Dogma.Personal.Transfer.HistoryBenefits
