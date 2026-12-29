import Dogma.OffsetLetter
set_option autoImplicit false
namespace Dogma.Offset.Triangle
open Cession Cut

structure Price where
  initial : Right
  wire : Option (Item Delivery)
  event : Cession.Event
  permitted : Bool := true
  deriving DecidableEq, Repr

def paid (p : Price) := (p.wire.map (fun x => x.what.units)).getD 0
def authentic (p : Price) :=
  match p.wire with
  | none => true
  | some x => p.initial.b.direct x && x.time.earlier p.event.move.date &&
              decide (x.what.units ≤ p.initial.b.units)
def interim (p : Price) :=
  {p.initial with b:={p.initial.b with units:=p.initial.b.units-paid p}}
def acquire (p : Price) (t : Moment) :=
  if authentic p then change (interim p) p.event t p.permitted else none

def Wire (p : Price) :=
  ∀ x, p.wire=some x → Qualifies p.initial.b x ∧ x.time.earlier p.event.move.date=true ∧
                           x.what.units ≤ p.initial.b.units

theorem wire_iff (p : Price) :
    authentic p=true ↔ Wire p := by
  cases h : p.wire <;> simp [authentic,Wire,h,direct_iff,and_assoc]
theorem acquire_iff (p : Price) (t : Moment) (s : Share) :
    acquire p t=some s ↔ Wire p ∧ Change (interim p) p.event t p.permitted s := by
  rw [← wire_iff,← change_iff]
  cases h : authentic p <;> simp [acquire,h]

theorem conservation (p : Price) (t : Moment) (s : Share) (ok : acquire p t=some s) :
    paid p+s.prior.b.units+s.acquired.b.units=p.initial.b.units ∧
    s.acquired.b.debtor=p.event.move.debtor ∧ s.acquired.b.creditor=p.event.move.next ∧
    s.acquired.b.key=p.event.move.key ∧ s.prior.b.creditor=p.event.move.old := by
  obtain ⟨g,h⟩ := (acquire_iff ..).mp ok
  have le : paid p ≤ p.initial.b.units := by
    cases e : p.wire with
    | none => simp [paid,e]
    | some x => simpa [paid,e] using (g x e).2.2
  have eq := (immutable _ _ _ _ _ ((change_iff ..).mpr h)).1
  have id := h.2.2.1
  have i := remains _ _ _ _ h.2.2.2.2.2.2.2.2 (ceiling _ _)
  refine ⟨?_,i.2.1.trans id.2.2.1,i.2.2.2.1,i.2.2.1.trans id.2.1,i.2.2.2.2.2.1.trans id.2.2.2.1⟩
  simp only [interim] at eq;omega


structure File where
  price : Price
  counter : Claim
  basis : Moment
  arose : Moment
  freeBefore : Bool
  mail : Mailbox
  available : Evidence := .yes
  exceptions : List Stop := []
  mayPay : Bool := false
  recordedBirth : Option Moment := none

  genericThing : Bool := false
  deriving Repr, DecidableEq

def proof (f : File) : Cut.Proof :=
  ⟨f.basis,f.arose,f.counter.term,f.counter.permittedEarly,f.freeBefore⟩

def generic (f : File) (s : Share) :=
  match s.acquired.b.object with
  | .thing _ => f.genericThing
  | _ => false

def material (f : File) (s : Share) :=
  Claim.mk s.acquired.b (.on s.acquired.terms.due) f.mayPay none f.exceptions (generic f s)

theorem generic_iff (f s) :
    (material f s).fungible=true ↔
      (∃ k, s.acquired.b.object=.thing k) ∧ f.genericThing=true := by
  cases g : s.acquired.b.object <;> simp [material,generic,g]

def links (f : File) (s : Share) (n : Item Statement) :=
  let m := f.price.event.move
  f.counter.b.creditor==m.debtor && f.counter.b.debtor==m.old &&
    n.what.fromParty==m.debtor && n.what.toParty==m.next &&
    s.acquired.b.creditor==m.next && s.acquired.b.debtor==m.debtor &&
    n.what.active==f.counter.b.key && n.what.passive==m.key &&
    n.deal==m.deal && m.date.through n.time

def Links (f : File) (s : Share) (n : Item Statement) :=
  let m := f.price.event.move
  f.counter.b.creditor=m.debtor ∧ f.counter.b.debtor=m.old ∧
    n.what.fromParty=m.debtor ∧ n.what.toParty=m.next ∧
    s.acquired.b.creditor=m.next ∧ s.acquired.b.debtor=m.debtor ∧
    n.what.active=f.counter.b.key ∧ n.what.passive=m.key ∧
    n.deal=m.deal ∧ m.date.through n.time=true

theorem links_iff (f : File) (s : Share) (n : Item Statement) :
    links f s n=true ↔ Links f s n := by simp [links,Links,Bool.and_eq_true,and_assoc]

theorem lost (f : File) (s : Share) (n : Item Statement) (t : Moment)
    (ok : acquire f.price t=some s) (r : links f s n=true) :
    reciprocal f.counter.b s.acquired.b=false ∧ n.what.toParty≠f.counter.b.debtor := by
  have h := ((acquire_iff ..).mp ok).2.2.2.1.2.2.2.2.1
  obtain ⟨_,e,_,w,c,_⟩ := (links_iff ..).mp r
  simp [reciprocal,e,c,w,h,Ne.symm h]



def earlierOf (a b : Moment) := if a.through b then a else b
def knownBy (p : Price) :=
  let k := earlierOf p.initial.terms.due p.event.move.date
  match p.wire with
  | some w => earlierOf k w.time
  | none => k

theorem earlierOf_iff (a b t) :
    Moment.through t (earlierOf a b)=true ↔ t.through a=true ∧ t.through b=true := by
  unfold earlierOf
  split <;> rename_i h <;> simp only [Moment.through_iff] at * <;> omega

theorem upper (p t) :
    Moment.through t (knownBy p)=true ↔
      t.through p.initial.terms.due=true ∧ t.through p.event.move.date=true ∧
      ∀ x, p.wire=some x → t.through x.time=true := by
  cases h : p.wire <;> simp [knownBy,h,earlierOf_iff,and_assoc]

theorem known (p) :
    (knownBy p).through p.initial.terms.due=true ∧ (knownBy p).through p.event.move.date=true ∧
      ∀ x, p.wire=some x → (knownBy p).through x.time=true :=
  (upper ..).mp (by simp [Moment.through])

def byThen (f : File) := f.recordedBirth.getD (knownBy f.price)




def original (f : File) (s : Share) (n : Item Statement) : Hearing.File :=
  let m := f.price.event.move
  let x := material f s
  let y := {x with b:={x.b with creditor:=m.old}}
  {d:=⟨y,f.counter,{n with what:={n.what with toParty:=m.old}},none⟩,
   bornActive:=f.arose,bornPassive:=byThen f,canPrepay:=f.mayPay,availableRight:=f.available}



def fitsDate (f : File) := (byThen f).through (knownBy f.price)

theorem fitsDate_iff (f : File) : fitsDate f=true ↔
    (byThen f).through f.price.initial.terms.due=true ∧
    (byThen f).through f.price.event.move.date=true ∧
    ∀ w, f.price.wire=some w → (byThen f).through w.time=true := upper ..

def priorRoom (v : Cut.Reading) (f : File) (u : Moment) :=
  v.view != Cut.View.realBefore || f.price.initial.terms.due.earlier u ||
    (f.mayPay && (byThen f).earlier u)



def barredAt (v : Cut.Reading) (f : File) (u : Moment) :=
  !atNotice v.view v.early (proof f) u ||
    (!priorRoom v f u && !(f.mayPay && f.recordedBirth.isNone))

def priorLimit (v : Cut.Reading) (f : File) (t : Moment) :=
  (times f.mail f.price.event.move t).any (barredAt v f)



def alreadyReady (v : Cut.Reading) (f : File) (t : Moment) :=
  let m := f.price.event.move
  !(times f.mail m t).isEmpty && screen v (proof f) (.received m.date) t==.yes &&
    priorRoom v f m.date

def timing (v : Cut.Reading) (f : File) (state : Cut.State) (t : Moment) :=
  if !fitsDate f then Evidence.conflict else
  let base := screen v (proof f) state t
  match state with
  | .received u =>
    if base==Evidence.yes && !priorRoom v f u then
      if f.mayPay && f.recordedBirth.isNone then Evidence.unknown else Evidence.no
    else base
  | .unknown =>
    if base==Evidence.unknown && priorLimit v f t then .no
    else if base==Evidence.unknown && alreadyReady v f t then .yes else base
  | _ => base

theorem timing_iff (v f state t) :
    timing v f state t=.yes ↔ (screen v (proof f) state t=.yes ∨
      state=.unknown ∧ ordered (proof f)=true ∧ priorLimit v f t=false ∧ alreadyReady v f t=true) ∧
    fitsDate f=true ∧ ∀ u, state=.received u → v.view=.realBefore →
      f.price.initial.terms.due.earlier u=true ∨
      f.mayPay=true ∧ (byThen f).earlier u=true := by
  cases hd : fitsDate f
  · simp [timing,hd]
  cases state with
  | received u =>
    have check : timing v f (.received u) t=.yes ↔
        screen v (proof f) (.received u) t=.yes ∧ priorRoom v f u=true := by
      cases g : screen v (proof f) (.received u) t <;> cases h : priorRoom v f u <;>
        simp [timing,hd,g,h]
      split <;> simp
    rw [check]
    by_cases r : v.view=.realBefore <;> simp [hd,priorRoom,r]
  | unknown =>
    cases q : ordered (proof f) <;> cases g : priorLimit v f t <;>
      cases k : alreadyReady v f t <;> simp [timing,hd,screen,q,g,k]
  | _ => simp [timing,hd]

theorem earlierWire (f w u) (may : f.mayPay=true) (fits : fitsDate f=true)
    (payment : f.price.wire=some w) (then_ : w.time.earlier u=true) :
    ∀ v, priorRoom v f u=true := by
  have a := ((fitsDate_iff ..).mp fits).2.2 w payment
  have e : (byThen f).earlier u=true := by
    simp only [Moment.through_iff,Moment.before_iff] at a then_ ⊢
    omega
  intro v
  simp [priorRoom,may,e]

def conditions (v : Cut.Reading) (f : File) (s : Share) (n : Item Statement) (t : Moment) :=
  links f s n && n.what.received==some t &&
  timing v f (Cut.boundary f.mail f.price.event.move t) t== .yes &&
  Hearing.verdict {} (original f s n) t== .yes

def Conditions (v : Cut.Reading) (f : File) (s : Share) (n : Item Statement) (t : Moment) :=
  Links f s n ∧ n.what.received=some t ∧
  timing v f (Cut.boundary f.mail f.price.event.move t) t=.yes ∧
  Hearing.verdict {} (original f s n) t=.yes

theorem conditions_iff (v : Cut.Reading) (f : File) (s : Share) (n : Item Statement) (t : Moment) :
    conditions v f s n t=true ↔ Conditions v f s n t := by
  simp [conditions,Conditions,links_iff,Bool.and_eq_true,and_assoc]
end Dogma.Offset.Triangle
