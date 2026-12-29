import Dogma.AstreinteChoice
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act




inductive ModeOfReceipt where | voluntary | enforced deriving Repr,DecidableEq

structure Receipt where
  e : Item Delivery
  mode : ModeOfReceipt
  deriving Repr,DecidableEq

structure Record where
  x : File
  award : Nat
  effective : Option Moment
  delivered : Option Receipt
  forceAfter : Option Moment

def start (r : Record) : Moment := ⟨r.x.case.start,0⟩

def fulfills (r : Record) (y : Receipt) :=
  let c := r.x.case
  c.date.earlier y.e.time && c.suit.obligation.direct y.e &&
    y.e.what.units==c.suit.obligation.units && y.e.uid != c.number &&
    (y.mode==ModeOfReceipt.voluntary ||
      r.effective.any (fun d => r.forceAfter.any (fun u => d.through u && u.earlier y.e.time)))

def usable (p c) (r : Record) (t : Moment) :=
  let f := r.x.case
  allowed p c r.x r.award && f.date.through t &&
  f.suit.completed==none && f.suit.closed==none &&
  tangible f.suit.obligation.object && (r.award==0 || f.date.through (start r)) &&
  r.effective.all (fun d => f.date.through d && (r.award==0 || d.through (start r))) &&
  r.delivered.all (fulfills r)

def Fulfilled (r : Record) (y : Receipt) :=
  let f := r.x.case
  f.date.earlier y.e.time=true ∧ Qualifies f.suit.obligation y.e ∧
    y.e.what.units=f.suit.obligation.units ∧ y.e.uid≠f.number ∧
    (y.mode=.voluntary ∨ ∃ d u,r.effective=some d ∧ r.forceAfter=some u ∧
      d.through u=true ∧ u.earlier y.e.time=true)

def Proper (p c) (r : Record) (t : Moment) :=
  let f := r.x.case
  Permitted p c r.x r.award ∧ f.date.through t=true ∧
  f.suit.completed=none ∧ f.suit.closed=none ∧
  tangible f.suit.obligation.object=true ∧ (r.award=0 ∨ f.date.through (start r)=true) ∧
  (∀ d,r.effective=some d → f.date.through d=true ∧ (r.award=0 ∨ d.through (start r)=true)) ∧
  ∀ y,r.delivered=some y → Fulfilled r y

theorem receipt (r y) : fulfills r y=true ↔ Fulfilled r y := by
  cases h : r.effective <;> cases f : r.forceAfter <;> simp [fulfills,Fulfilled,Option.any,h,f,direct_iff,and_assoc]

theorem coherent (p c r t) : usable p c r t=true ↔ Proper p c r t := by
  cases e : r.effective <;> cases h : r.delivered <;>
    simp [usable,Proper,text,e,h,Option.all,receipt,and_assoc]

def finalAt (r : Record) (t : Moment) :=
  r.effective.any (fun u => u.through t)

def receiptAt (r : Record) (t : Moment) :=
  (r.delivered.filter (fun y => y.e.time.through t)).map Receipt.mode

def openAt (r t) := finalAt r t && (receiptAt r t).isNone

theorem finality (r t) : finalAt r t=true ↔ ∃ u,r.effective=some u ∧ u.through t=true := by
  cases h : r.effective <;> simp [finalAt,h,Option.any]

theorem actual (r t m) : receiptAt r t=some m ↔
    ∃ y,r.delivered=some y ∧ y.e.time.through t=true ∧ y.mode=m := by
  cases h : r.delivered with
  | none => simp [receiptAt,h,Option.filter]
  | some y => cases k : y.e.time.through t <;> simp [receiptAt,h,k,Option.filter]

theorem expected (r t) : openAt r t=true ↔
    (∃ u,r.effective=some u ∧ u.through t=true) ∧
    ∀ y,r.delivered=some y → y.e.time.through t=false := by
  cases h : r.delivered with
  | none => simp [openAt,finality,receiptAt,h,Option.filter]
  | some y => cases k : y.e.time.through t <;> simp [openAt,finality,receiptAt,h,k,Option.filter]



def endTime (r : Record) (t : Moment) :=
  ((r.delivered.map Receipt.e).map Item.time).filter (fun d => d.through t) |>.getD t

def periods (r : Record) (t : Moment) :=
  if finalAt r t then
    match r.x.case.scale with
    | .single => if (start r).earlier (endTime r t) then 1 else 0
    | .perDay => (endTime r t).day-r.x.case.start
  else 0

def due (r : Record) (t : Moment) := r.award*periods r t

def OpenDays (r : Record) (t : Moment) (k : Nat) :=
  (finalAt r t=false ∧ k=0) ∨
  (finalAt r t=true ∧
    ((r.x.case.scale=.perDay ∧ k+r.x.case.start=max r.x.case.start (endTime r t).day) ∨
      (r.x.case.scale=.single ∧
        (((start r).earlier (endTime r t)=true ∧ k=1) ∨
         ((start r).earlier (endTime r t)=false ∧ k=0)))))

theorem length (r t k) : periods r t=k ↔ OpenDays r t k := by
  cases g : finalAt r t <;> cases a : r.x.case.scale <;> cases h : (start r).earlier (endTime r t) <;>
    simp [periods,OpenDays,g,a,h] <;> omega

theorem owed (r t n) : due r t=n ↔ ∃ k,OpenDays r t k ∧ r.award*k=n := by
  simp only [due,←length,exists_eq_left']

def observe (p c r t) :=
  if usable p c r t then some (finalAt r t,openAt r t,receiptAt r t,due r t) else none

theorem record (p c r t a b m n) : observe p c r t=some (a,b,m,n) ↔
    Proper p c r t ∧ finalAt r t=a ∧ openAt r t=b ∧ receiptAt r t=m ∧
    ∃ k,OpenDays r t k ∧ r.award*k=n := by
  simp [observe,coherent,←owed,and_assoc]

end Dogma.Redress.Nature.Choice.Act
