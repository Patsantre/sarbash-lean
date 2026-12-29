import Dogma.GuaranteeReturn



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse
open Guarantee.Ledger Guarantee.Call

inductive TypeOfPayment where | performance | sanction deriving DecidableEq, Repr
inductive Source where | agreement | approval deriving DecidableEq, Repr
inductive ExceptionScope where | separate | common deriving DecidableEq, Repr


inductive Approach where | internal | atPayment | both deriving DecidableEq, Repr
inductive Allocation where | silent | credit | insurance deriving DecidableEq, Repr
inductive Presumption where | statutory | priceShifts deriving DecidableEq, Repr
structure Permit where
  instrument : Key
  guarantor : Person
  principal : Person
  payment : Key
  reason : TypeOfPayment
  amount : Nat
  given : Moment
  source : Source
def attaches (g : Undertaking) (z : Item Payment) (kind : TypeOfPayment) (t : Moment) (p : Permit) :=
  p.instrument==g.id && p.guarantor==g.parties.guarantor && p.principal==g.parties.principal &&
    p.payment==z.uid && p.reason==kind && p.given.through t &&
    (p.source==Source.approval || p.given.through z.time)
theorem attaches_iff (g z kind t p) :
    attaches g z kind t p=true ↔ p.instrument=g.id ∧ p.guarantor=g.parties.guarantor ∧
    p.principal=g.parties.principal ∧ p.payment=z.uid ∧ p.reason=kind ∧ p.given.through t=true ∧
    (p.source=.approval ∨ p.given.through z.time=true) := by
  simp [attaches,and_assoc]
def allowance (g : Undertaking) (z : Item Payment) (k : TypeOfPayment) (cut : Moment)
    (r : Source) (ps : List Permit) :=
  ((ps.filter (fun p => attaches g z k cut p && p.source==r)).map Permit.amount).foldr max 0
theorem upTo (g z k t r ps n) (positive : 0<n) : n≤allowance g z k t r ps ↔
    ∃ p ∈ ps, attaches g z k t p=true ∧ p.source=r ∧ n≤p.amount := by
  have biggest (a b : Nat) : n ≤ max a b ↔ n≤a ∨ n≤b := by omega
  induction ps with
  | nil => simp [allowance]; omega
  | cons p ps ih =>
    unfold allowance at *
    cases a : attaches g z k t p <;> by_cases u : p.source=r <;>
      simp [List.filter,a,u,ih,biggest]
    have m : (p.source==r)=false := by
      cases F : p.source==r
      · rfl
      · exact False.elim (u (eq_of_beq F))
    simpa [m] using ih

def credit (m : Allocation) (rule : Presumption) (price : Nat) :=
  match m with
  | .insurance => false
  | .credit => true
  | .silent => rule==Presumption.statutory || price==0
structure Parts where
  standard : Nat
  contract : Nat
  approval : Nat
  deriving Repr, DecidableEq
def Parts.all (p : Parts) := p.standard+p.contract+p.approval
def divide (risk : Bool) (paid conforms pact consent : Nat) :=
  let regular := min conforms paid
  let extra := min pact (paid-regular)
  Parts.mk (if risk then regular else 0) extra (min paid consent - regular - extra)

theorem no_repeat (r paid conforms pact consent) :
    let p := divide r paid conforms pact consent
    p.contract+p.approval=max (min pact (paid-min conforms paid)) (min paid consent-min conforms paid) ∧
    p.all≤paid := by
  simp [divide,Parts.all]
  cases r <;> simp <;> omega
theorem allowed_iff (r paid conforms pact consent n) (pos : 0<n) :
    let p := divide r paid conforms pact consent
    n≤p.contract+p.approval ↔ min conforms paid + n≤paid ∧
      (n≤pact ∨ min conforms paid + n≤consent) := by
  simp [divide]
  omega

def recover (v : ExceptionScope) (k : TypeOfPayment) (t : Moment) (e : Item Payment)
    (risk : Bool) (conforming : Nat) (ps : List Permit) :=
  if applyTo bank 8 t e then
    let c := allowance bank e k t .agreement ps
    let p := allowance bank e k t .approval ps
    match k with
    | .performance => (divide risk e.what.units conforming c p).all
    | .sanction => min e.what.units (if v=.common then max c p else c)
  else 0

theorem bound (v k t e r n ps) :
    recover v k t e r n ps≤e.what.units := by
  unfold recover
  split
  · cases k
    · exact (no_repeat _ _ _ _ _).2
    · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

def order := money 1 14 2 8 100
def sanction := money 2 15 1 8 5
def written : Permit := ⟨5,3,2,1,.performance,100,⟨14,1⟩,.approval⟩
def express : Permit := ⟨5,3,2,2,.sanction,5,⟨15,2⟩,.approval⟩
def deduct (v : ExceptionScope) (t : Moment) (ps : List Permit) :=
  recover v .performance t order true 100 ps + recover v .sanction t sanction false 0 ps
def time : Moment := ⟨16,1⟩


def linked (g : Undertaking) (p : Rule) (f : Request) (e : Item Payment) (t : Moment) :=
  applyTo g f.main.demand t e && f.main.guarantee==g.id && f.main.fromParty==g.parties.named &&
    f.main.toParty==g.parties.guarantor && f.subject==g.object && f.ground==g.trigger &&
    decide (0<f.requested) && decide (0<e.what.units) &&
    (Review.arrived f).any (fun u => Review.submitted g p f (chosen p f.main.sent u) &&
      (Review.point u).earlier e.time)
theorem linked_iff (g p f e t) : linked g p f e t=true ↔
    applyTo g f.main.demand t e=true ∧ f.main.guarantee=g.id ∧ f.main.fromParty=g.parties.named ∧
    f.main.toParty=g.parties.guarantor ∧ f.subject=g.object ∧ f.ground=g.trigger ∧
    0<f.requested ∧ 0<e.what.units ∧ ∃ u, Review.arrived f=some u ∧
      Review.submitted g p f (chosen p f.main.sent u)=true ∧ (Review.point u).earlier e.time=true := by
  cases h : Review.arrived f <;> simp [linked,h,Option.any,and_assoc]

def approvedPayment (v : Approach) (g : Undertaking) (p : Rule) (f : Request)
    (e : Item Payment) (t : Moment) (ps : List Permit) (risk : Bool) (cap : Nat) :=
  let formal := paperwork g p f && decide (f.requested≤cap)
  let regular := if formal then min f.requested cap else 0
  let consent := allowance g e .performance t .approval ps
  let pact := allowance g e .performance t .agreement ps
  if linked g p f e t && Settlement.resolve silent e.time.day g.quantity == some cap then
    (decide (e.what.units≤min f.requested cap) && decide (f.requested≤cap) &&
      (formal || (v==Approach.both && decide (e.what.units≤consent)) ||
        (v==Approach.atPayment && decide (e.what.units≤allowance g e .performance e.time .approval ps))),
      (divide risk e.what.units regular pact consent).all)
  else (false,0)

theorem paidOnly (v g p f e t ps risk cap) :
    let z := approvedPayment v g p f e t ps risk cap
    z.2 ≤ e.what.units ∧
      (0<z.2 → linked g p f e t=true ∧ Settlement.Calculates silent e.time.day g.quantity cap) ∧
      (z.1=true → e.what.units≤min f.requested cap ∧ f.requested≤cap) := by
  simp only [approvedPayment]
  split
  · rename_i h
    have a := Bool.and_eq_true _ _ |>.mp h
    have q := (Settlement.calculates ..).mp (eq_of_beq a.2)
    refine ⟨(no_repeat ..).2, fun _ => ⟨a.1,q⟩,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact fun y => y.1
  · simp

theorem ordinary (v g p f e t cap) (l : linked g p f e t=true)
    (q : Settlement.Calculates silent e.time.day g.quantity cap) (h : paperwork g p f=true) (size : f.requested≤cap) :
    (approvedPayment v g p f e t [] true cap).2=min e.what.units (min f.requested cap) := by
  simp [approvedPayment,l,Settlement.calculates,q,h,size,divide,Parts.all,allowance]
  omega

theorem excessive (v g p f e t risk cap) (size : cap<f.requested) :
    approvedPayment v g p f e t [] risk cap=(false,0) := by
  simp [approvedPayment,Nat.not_le_of_lt size,divide,Parts.all,allowance]

def out (v : Approach) (f : Request) (ps : List Permit) :=
  approvedPayment v bank prescribed f order time ps true 100

theorem another :
    let small := {amended with requested:=1}
    let wrong := {amended with main:={amended.main with demand:=9}}
    let extra := {written with amount:=15,source:=.agreement}
    let later := {amended with main:={amended.main with delivery:=.received ⟨14,3⟩}}
    out .internal small []=(false,1) ∧
    out .internal small [extra,{written with amount:=60}]=(false,60) ∧
    out .both small [written]=(false,100) ∧
    out .internal wrong []=(false,0) ∧ out .both wrong [written]=(false,0) ∧
    out .both {amended with subject:=.bonds 1} [written]=(false,0) ∧
    out .both {amended with main:={amended.main with fromParty:=7}} [written]=(false,0) ∧
    out .both later [written]=(false,0) ∧
    out .both {amended with main:={amended.main with delivery:=.received ⟨14,2⟩}} [written]=(false,0) ∧
    out .internal {amended with main:={amended.main with delivery:=.received ⟨14,1⟩}} []=(true,100) ∧
    out .both file [written,written]=(true,100) := by
  repeat' first | apply And.intro | rfl

theorem oversize :
    let late := {written with given:=⟨15,1⟩}
    out .internal amended []=(true,100) ∧
    out .internal {amended with requested:=101} []=(false,0) ∧
    out .both {amended with requested:=101} [written]=(false,100) ∧
    out .atPayment file [written]=(true,100) ∧
    out .atPayment file [late]=(false,100) ∧
    out .internal file [late]=(false,100) ∧ out .both file [late]=(true,100) := by
  repeat' first | apply And.intro | rfl

theorem sanction_only :
    deduct .separate time [written]=100 ∧ deduct .common time [written]=100 ∧
    deduct .separate time [written,express]=100 ∧ deduct .common time [written,express]=105 ∧
    deduct .common ⟨15,1⟩ [written,express]=100 ∧
    deduct .common time [{express with principal:=9}]=100 ∧
    deduct .common time [{express with payment:=1}]=100 ∧
    deduct .common time [{express with source:=.agreement}]=100 ∧
    deduct .separate time [{express with source:=.agreement,given:=⟨13,1⟩}]=105 ∧
    recover .common .sanction time {sanction with what:={sanction.what with received:=false}}
      false 0 [express]=0 := by
  repeat' first | apply And.intro | rfl
theorem two_sides :
    out .internal file []=(false,0) ∧ out .internal file [written]=(false,100) ∧
    out .both file [written]=(true,100) ∧ out .internal amended [written]=(true,100) ∧
    out .internal file [{written with payment:=3}]=(false,0) ∧
    out .internal file [{written with given:=⟨16,2⟩}]=(false,0) ∧
    out .internal file [{written with amount:=60}]=(false,60) ∧
    (divide (credit .silent .statutory 2) 80 80 0 0).all=80 ∧
    (divide (credit .silent .priceShifts 2) 80 80 0 0).all=0 ∧
    (divide (credit .insurance .statutory 2) 80 80 0 0).all=0 ∧
    (divide (credit .insurance .statutory 0) 80 80 0 0).all=0 ∧
    (divide (credit .silent .statutory 0) 80 80 0 0).all=80 ∧
    divide true 130 90 15 115=⟨90,15,10⟩ := by
  repeat' first | apply And.intro | rfl
def prior (cap permission ordinary : Nat) :=
  let p := divide (ordinary==1) 130 90 cap permission
  [p.standard,p.contract,p.approval,p.all,130-p.all]
def priorSingle (asked paid allowed : Nat) :=
  let p := divide true paid asked 0 allowed
  [p.standard,p.approval,p.all,paid-p.all]
end Dogma.Guarantee.Recourse
