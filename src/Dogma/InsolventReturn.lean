import Dogma.CashFraction
import Dogma.LossFraction
import Dogma.Windup



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Insolvent
open Passive

structure Case where
  origin : Entry
  openFor : Person
  openAt : Moment
  bankruptcy : Evidence
  registry : Key
  endRecord : Windup.Entry
  noSpecial : Evidence
  noOtherTerms : Evidence
  fullLedger : Evidence

def regular (d : Case) (c s : Moment) :=
  d.origin.terms==.ordinary && d.noOtherTerms==.yes &&
  d.openFor != d.origin.payer && decide (d.openFor∈ids d.origin) &&
  d.origin.t.earlier d.openAt && d.openAt.earlier d.endRecord.when &&
  d.bankruptcy==.yes && d.registry==d.endRecord.id && d.openFor==d.endRecord.entity &&
  d.endRecord.kind==.liquidation && d.endRecord.when.through c && c.through s

theorem facts (d c s) : regular d c s=true ↔
    d.origin.terms=.ordinary ∧ d.noOtherTerms=.yes ∧
    d.openFor≠d.origin.payer ∧ d.openFor∈ids d.origin ∧
    d.origin.t.earlier d.openAt=true ∧ d.openAt.earlier d.endRecord.when=true ∧
    d.bankruptcy=.yes ∧ d.registry=d.endRecord.id ∧ d.openFor=d.endRecord.entity ∧
    d.endRecord.kind=.liquidation ∧ d.endRecord.when.through c=true ∧ c.through s=true := by
  simp [regular,and_assoc]

def receivedBack (f : Entry) (c : Moment) (p : Person) :=
  repaid f.b.file f.payer p f.t c f.steps

def fromStep (f : Entry) (c : Moment) (p : Person) (e : Step) :=
  contribution f.b.file f.payer p f.t c e

def slip (f : Entry) (c : Moment) (p : Person) (e : Step) : Item Delivery :=
  ⟨e.uid,e.deal,e.time,⟨e.what.which,p,f.payer,f.b.file.object,fromStep f c p e⟩⟩

def stream (f : Entry) (c : Moment) (p : Person) : List Step → List (Item Delivery)
  | [] => []
  | e::es => if 0<fromStep f c p e then slip f c p e::stream f c p es else stream f c p es

theorem originOf (f c p es y) : y∈stream f c p es ↔
    ∃ e∈es,0<fromStep f c p e ∧ y=slip f c p e := by
  induction es with
  | nil => simp [stream]
  | cons e es ih =>
    simp only [stream,List.mem_cons]
    split
    · next k =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (a|⟨z,m,v,d⟩)
        · exact ⟨_,.inl rfl,k,a⟩
        exact ⟨_,.inr m,v,d⟩
      · rintro ⟨z,rfl|m,v,d⟩
        · exact .inl d
        exact .inr ⟨_,m,v,d⟩
    · next k =>
      rw [ih]
      exact ⟨fun ⟨x,m,z,w⟩ => ⟨x,.inr m,z,w⟩,fun ⟨x,m,z,w⟩ =>
        ⟨x,m.resolve_left (by intro a;subst x;exact k z),z,w⟩⟩

theorem actualSlip (f c p e) (h : 0<fromStep f c p e) :
    e.what.act=.paid p f.payer f.b.file.object (fromStep f c p e) ∧
    e.deal=f.b.file.deal ∧ e.what.which=f.b.file.key ∧
    f.t.earlier e.time=true ∧ e.time.through c=true := by
  cases a : e.what.act <;> simp [fromStep,contribution,a] at h ⊢
  split at h
  · rename_i k
    simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at k
    obtain ⟨d,u,_,r,g,o,v,w⟩ := k
    simp [a,d,u,r,g,o,v,w,inside] at *
    simp_all
  contradiction

def units : List (Item Delivery) → Nat
  | [] => 0
  | y::ys => y.what.units+units ys

theorem exactSum (f p c es) :
    units (stream f c p es)=repaid f.b.file f.payer p f.t c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [stream,repaid]
    split
    · rw [units,ih];rfl
    · next h =>
      have g := Nat.eq_zero_of_not_pos h
      unfold fromStep at g
      rw [g,Nat.zero_add,ih]

theorem timely (b : Bond) (t : Moment) (xs : List (Item Delivery))
    (h : ∀ y∈xs, Qualifies b y ∧ y.time.earlier t=true) :
    volume b t xs=units xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q,k⟩ := h e (.head _)
    have g : e.time.through t=true := by simp [Moment.through,k]
    simp [volume,units,g,(direct_iff ..).mpr q,ih (fun y m => h y (.tail _ m))]
end Dogma.Plural.ShareBack.Fraction.Insolvent
