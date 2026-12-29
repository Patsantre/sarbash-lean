import Dogma.GuaranteeRecourse
import Dogma.GuaranteeCourse




set_option autoImplicit false
namespace Dogma.Guarantee.Unified
open Guarantee.Call Guarantee.Review Guarantee.Ledger

def external (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) :=
  three x.base.parties && (decide (x.base.quantity=Obligations.IndependentGuarantee.Quantity.fixed x.payable) &&
    cleared x f .demand && Recourse.linked x.base x.terms f e t &&
    decide (e.what.units≤f.requested))

def External (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) :=
  three x.base.parties = true ∧
  x.base.quantity=Obligations.IndependentGuarantee.Quantity.fixed x.payable ∧
  paperwork x.base x.terms f=true ∧ x.linked=x.base.secured ∧ f.subject=x.base.object ∧
  f.requested≤x.payable ∧ x.limit=x.base.last ∧
  CompleteInventory x f .demand ∧ test .demand f x.exhibits x.since x.stamps=true ∧
  e.deal=x.base.id ∧ e.what.guarantor=x.base.parties.guarantor ∧
  e.what.beneficiary=x.base.parties.named ∧ e.what.asset=x.base.object ∧
  e.what.received=true ∧ x.base.issued.through e.time=true ∧ e.time.through t=true ∧
  e.what.call=f.main.demand ∧ 0<e.what.units ∧ e.what.units≤f.requested ∧
  submitted x.base x.terms f x.filed=true ∧
  ∃ u, arrived f=some u ∧ (point u).earlier e.time=true

theorem external_iff (x f e t) : external x f e t=true ↔ External x f e t := by
  simp only [external,Bool.and_eq_true,decide_eq_true_eq,check_iff,Recourse.linked_iff,
    post_iff,and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,p,a,b,_,n,k,w,_,i,s,dm,g,r,o,z,start,fin,l,_,_,_,_,_,_,_,u,⟨d,h,_,before⟩,le⟩
    exact ⟨q,p,a,b,n,k,i,s,dm,g,r,o,z,start,fin,l,u,le,w,d,h,before⟩
  · rintro ⟨q,p,a,b,n,k,i,s,dm,g,r,o,z,start,fin,l,u,le,w,d,h,before⟩
    have pos := Nat.lt_of_lt_of_le u le
    obtain ⟨guarantee,wrote,received,_,event,_⟩ := (form_iff ..).mp p
    have val : Settlement.Calculates silent x.filed.day x.base.quantity x.payable := by rw [q]; exact .inl rfl
    obtain ⟨j,hj,_,eq⟩ := ((submitted_iff ..).mp w).2.2.2.2.1
    obtain rfl := Option.some.inj (hj.symm.trans h)
    exact ⟨q,p,a,b,pos,n,k,w,val,i,s,dm,g,r,o,z,start,fin,l,u,guarantee,wrote,received,b,
      event.symm,pos,u,⟨j,h,eq ▸ w,before⟩,le⟩


theorem inUnits (x f e t) (h : External x f e t) :
    Register.discharge x.base x.terms x.payable f [] t [e]=some
      ⟨x.payable,x.payable-e.what.units,f.requested-e.what.units⟩ ∧
    Recourse.approvedPayment .internal x.base x.terms f e t [] true x.payable=(true,e.what.units) := by
  have rest := ((Bool.and_eq_true ..).mp ((external_iff ..).mpr h)).2
  obtain ⟨⟨⟨q,c⟩,l⟩,le⟩ := (by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using rest :
    ((x.base.quantity=Obligations.IndependentGuarantee.Quantity.fixed x.payable ∧
      cleared x f .demand=true) ∧ Recourse.linked x.base x.terms f e t=true) ∧
      e.what.units≤f.requested)
  obtain ⟨p,_,a,n,k,_,_,_,one,_⟩ := (check_iff ..).mp c
  obtain ⟨d,_,_,_,_,_,_,_,u,m,sub,before⟩ := (Recourse.linked_iff ..).mp l
  have byThis := ((post_iff ..).mp d).2.2.2.2.2.2.1
  have active : (point u).through t=true := by
    simp only [Moment.through_iff,Moment.before_iff] at before byThis ⊢
    omega
  have ok : allowed x.base t e=true := ((Bool.and_eq_true ..).mp d).1
  have upper := Nat.le_trans le k
  constructor
  · rw [Register.discharge_iff]
    have proper : Register.Proper x.base x.terms x.payable t [e] f := by
      refine ⟨p,a,n,k,⟨u,m,active,sub⟩,?_,Bundle.singleKind _ _ _ p one.2.1⟩
      simpa [total,d] using le
    have source : Register.opened f e=true :=
      (Register.open_iff ..).mpr ⟨((post_iff ..).mp d).2.2.2.2.2.2.2.1.symm,u,m,before⟩
    have joint : Register.Supported x.base x.terms x.payable t [e] [f] := by
      simp [Register.Supported,q,Register.Separate,proper,total,ok,upper,source]
    refine ⟨joint,.cons _ _ .nil (by simp),rfl,?_,?_⟩
    · simp [total,ok]
    · simp [total,d]
      omega
  · apply Prod.ext
    · have val : Settlement.Calculates silent e.time.day x.base.quantity x.payable := by rw [q]; exact .inl rfl
      simp [Recourse.approvedPayment,l,p,k,le,Settlement.calculates,val,upper]
      omega
    · have val : Settlement.Calculates silent e.time.day x.base.quantity x.payable := by rw [q]; exact .inl rfl
      rw [Recourse.ordinary _ _ _ _ _ _ _ l val p k]
      omega



def monetary : Asset → Bool
  | .money _ => true
  | _ => false

theorem currency (a) : monetary a=true ↔ ∃ c, a=Obligations.IndependentGuarantee.Subject.money c := by
  cases a <;> simp [monetary]

def Conditions (x f e t) := External x f e t ∧
  (∃ c, x.base.object=Obligations.IndependentGuarantee.Subject.money c)

def evidence (x f e t) := external x f e t && monetary x.base.object

theorem evidence_iff (x f e t) : evidence x f e t=true ↔ Conditions x f e t := by
  simp [evidence,Conditions,currency,external_iff]

theorem settles (x f e t) (h : Conditions x f e t) :
    Register.discharge x.base x.terms x.payable f [] t [e]=some
      ⟨x.payable,x.payable-e.what.units,f.requested-e.what.units⟩ ∧
    Recourse.approvedPayment .internal x.base x.terms f e t [] true x.payable=(true,e.what.units) :=
  inUnits _ _ _ _ h.1

def scene (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) :=
  if evidence x f e t then
    (Register.discharge x.base x.terms x.payable f [] t [e]).map (fun a =>
      (a.remainingLimit,a.onDemand,(Recourse.approvedPayment .internal x.base x.terms f e t [] true x.payable).2))
  else none
theorem scene_iff (x f e t z) : scene x f e t=some z ↔ Conditions x f e t ∧
    z=(x.payable-e.what.units,f.requested-e.what.units,e.what.units) := by
  by_cases h : Conditions x f e t
  · obtain ⟨a,b⟩ := settles _ _ _ _ h
    rw [scene,if_pos ((evidence_iff ..).mpr h),a]
    simp only [Option.map_some,b,Option.some.injEq,h,true_and]
    exact ⟨fun v => (Option.some.inj v).symm,fun v => congrArg some v.symm⟩
  · simp [scene,evidence_iff,h]

def audit := {caseFile with base:=bank,limit:=20}
theorem shared :
    let e := Recourse.order
    let t := Recourse.time
    scene audit amended e t=some (0,0,100) ∧
    scene audit amended {e with what:={e.what with units:=40}} t=some (60,60,40) ∧
    scene audit {amended with requested:=101} e t=none ∧
    scene audit {amended with requested:=1} e t=none ∧
    scene {audit with exhibits:=[]} amended e t=none ∧
    scene audit amended {e with time:=⟨11,1⟩} t=none ∧
    scene audit amended {e with time:=⟨11,2⟩} t=some (0,0,100) ∧
    scene audit amended {e with what:={e.what with guarantor:=4}} t=none := by
  repeat' first | apply And.intro | rfl

theorem distinctParties (x f e t z) (h : scene x f e t=some z) :
    x.base.parties.principal ≠ x.base.parties.named ∧
    x.base.parties.principal ≠ x.base.parties.guarantor ∧
    x.base.parties.guarantor ≠ x.base.parties.named := by
  simpa [three,and_assoc] using ((scene_iff ..).mp h).1.1.1

theorem diagonal :
    let e := Recourse.order
    let t := Recourse.time
    let set := fun p => {audit with base:={bank with parties:=p}}
    scene (set ⟨3,1,3⟩) amended e t = none ∧
    scene (set ⟨1,1,3⟩) amended e t = none ∧
    scene (set ⟨2,3,3⟩) {amended with main:={amended.main with fromParty:=3}}
      {e with what:={e.what with beneficiary:=3}} t = none ∧
    scene (set ⟨2,1,3⟩) amended e t = some (0,0,100) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Unified
