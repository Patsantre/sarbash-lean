import Dogma.PaperDeadline




set_option autoImplicit false
namespace Dogma.Personal.LaterPapers
open Transfer Papers.Listing
open Transfer.Collateral (Case titleOf clause)
open Papers.Listing.Delay (Pact)

structure Duty where
  right : Result
  giver : Person
  recipient : Person
  basis : Key
  receipt : Key
  deriving Repr, DecidableEq

def arise (b : Case) : Option Duty :=
  (titleOf b).bind fun z =>
  if clause b .documents = some true then
    some ⟨z,b.payment.i.creditor,b.payment.i.surety,b.payment.i.id,b.payment.paid.delivery.uid⟩
  else none

def FoundedDuty (b : Case) (d : Duty) : Prop :=
  Papers.bound b.payment b.claim b.paid = true ∧
  clause b .title = some true ∧ Law b.payment b.cut ∧ made b.payment = d.right ∧
  clause b .documents = some true ∧ d.giver = b.payment.i.creditor ∧
  d.recipient = b.payment.i.surety ∧ d.basis = b.payment.i.id ∧
  d.receipt = b.payment.paid.delivery.uid

theorem arise_iff (b d) : arise b = some d ↔ FoundedDuty b d := by
  unfold arise FoundedDuty
  rw [Option.bind_eq_some]
  constructor
  · rintro ⟨z,h,e⟩
    split at e
    · rename_i k
      cases e
      obtain ⟨a,c,l,m⟩ := (Papers.convey_iff ..).mp h
      exact ⟨a,c,l,m,k,rfl,rfl,rfl,rfl⟩
    · cases e
  · cases d
    rintro ⟨a,c,l,m,k,rfl,rfl,rfl,rfl⟩
    exact ⟨_,(Papers.convey_iff ..).mpr ⟨a,c,l,m⟩,if_pos k⟩

theorem payment (b d) (h : arise b = some d) :
    d.right.date = b.payment.paid.delivery.time ∧
    d.right.date.through b.cut = true ∧
    d.right.successor.units = b.payment.paid.attributed ∧ 0 < d.right.successor.units ∧
    d.right.successor.creditor = d.recipient ∧ d.right.terms = b.payment.primary.terms := by
  obtain ⟨_,_,law,m,_,_,toP,_,_⟩ := (arise_iff ..).mp h
  obtain ⟨_,_,_,owner,terms,date,sum,_⟩ := extent _ _ _ ((title ..).mpr ⟨law,m⟩)
  obtain ⟨_,_,_,_,_,_,cut,_,_,_,_,cash,_⟩ := law
  exact ⟨date.trans cash.2.1.symm,date.symm ▸ cut,sum,
    sum.symm ▸ cash.2.2.2.2.2.2.2.1,owner.trans toP.symm,terms⟩


theorem noVisits (b d v f) (h : arise b = some d) (ok : valid b v f [] = true) :
    dossier b v f [] = some (d.right,.remaining (required v f)) ∧ required v f ≠ [] := by
  obtain ⟨a,c,l,m,q,_⟩ := (arise_iff ..).mp h
  refine ⟨(known ..).mpr ⟨(Papers.convey_iff ..).mpr ⟨a,c,l,m⟩,q,ok,?_⟩,?_⟩
  · simp [rest,visible]
    induction required v f <;> simp [*]
  · simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.2

inductive Way where
  | personal | courier | registered
  deriving Repr, DecidableEq

structure Service where
  act : Visit
  way : Way
  deriving Repr, DecidableEq



structure Term where
  pact : Pact
  way : Option Way
  deriving Repr, DecidableEq

structure Input where
  b : Case
  view : Viewpoint
  file : Papers.Listing.File
  events : List Service
  recorded : Evidence
  ordinary : Moment
  agreement : Option Term

inductive Rule where
  | usual (limit : Moment)
  | agreed (a : Term)
  deriving Repr, DecidableEq

def Rule.limit : Rule → Moment
  | .usual t => t
  | .agreed a => a.pact.limit




def fits (x : Input) (z : Result) (p : Pact) :=
  p.id == x.b.payment.i.id &&
  Exceptions.pair x.b.payment.i.creditor x.b.payment.i.surety p.parties.1 p.parties.2 &&
  p.effective == .yes && Delay.distinct p && p.agreed.through x.ordinary &&
  z.date.through p.limit && p.agreed.through p.limit

def Permitted (x : Input) (z : Result) (p : Pact) :=
  let i := x.b.payment.i
  p.id = i.id ∧
  ((i.creditor = p.parties.1 ∧ i.surety = p.parties.2) ∨
    (i.creditor = p.parties.2 ∧ i.surety = p.parties.1)) ∧
  p.effective = .yes ∧ (∀ k, p.form = .separate k → k ≠ p.id) ∧
  p.agreed.through x.ordinary = true ∧ z.date.through p.limit = true ∧
  p.agreed.through p.limit = true

theorem fits_iff (x z p) : fits x z p = true ↔ Permitted x z p := by
  cases h : p.form <;> simp [fits,Permitted,Exceptions.pair,Delay.distinct,h,and_assoc]



def select (x : Input) (z : Result) (t : Moment) : Option Rule :=
  if z.date.through x.ordinary then
    match x.agreement with
    | none => some (.usual x.ordinary)
    | some a =>
      if t.earlier a.pact.agreed then some (.usual x.ordinary)
      else if fits x z a.pact then some (.agreed a) else none
  else none

def Governs (x : Input) (z : Result) (t : Moment) (r : Rule) :=
  z.date.through x.ordinary = true ∧
  match r with
  | .usual u => x.ordinary = u ∧ ∀ a, x.agreement = some a → t.earlier a.pact.agreed = true
  | .agreed a => x.agreement = some a ∧ a.pact.agreed.through t = true ∧ Permitted x z a.pact

theorem notBefore (s t : Moment) : s.earlier t = false ↔ t.through s = true := by
  rw [← Bool.not_eq_true,Moment.before_iff,Moment.through_iff]
  omega

theorem select_iff (x z t r) : select x z t = some r ↔ Governs x z t r := by
  cases q : x.agreement with
  | none => cases r <;> simp [Governs,select,q]
  | some a =>
    cases r with
    | usual u =>
      cases h : t.earlier a.pact.agreed <;> cases w : fits x z a.pact <;>
        simp [Governs,select,q,h,w]
    | agreed a' =>
      by_cases eq : a = a'
      · subst a'
        cases h : t.earlier a.pact.agreed <;> cases w : fits x z a.pact <;>
          simp [Governs,select,q,← fits_iff,← notBefore,h,w]
      · cases h : t.earlier a.pact.agreed <;> cases w : fits x z a.pact <;>
          simp [Governs,select,q,h,w,eq]

theorem prior (x : Input) (z : Result) (t : Moment) (a : Term) (h : t.earlier a.pact.agreed = true) :
    select {x with agreement := some a} z t = select {x with agreement := none} z t := by
  simp [select,h]

theorem afterDefault (x : Input) (z : Result) (t : Moment) (a : Term)
    (past : x.ordinary.earlier a.pact.agreed = true)
    (seen : a.pact.agreed.through t = true) :
    select {x with agreement := some a} z t = none := by
  have old : a.pact.agreed.through x.ordinary = false := by
    rw [← Bool.not_eq_true,← notBefore,past]; decide
  simp [select,(notBefore ..).mpr seen,fits,old]


theorem oldRejects (b : Case) (z : Result) (p : Pact) (h : z.date.through p.agreed = true) :
    Papers.Listing.Delay.applies b z p = false := by
  simp [Papers.Listing.Delay.applies,(notBefore ..).mpr h]

theorem beforePayment (b : Case) (early : b.cut.earlier b.payment.paid.delivery.time = true) :
    arise b = none := by
  cases w : arise b with
  | none => rfl
  | some d =>
    obtain ⟨eq,le,_⟩ := payment _ _ w
    rw [eq,← notBefore,early] at le
    contradiction

end Dogma.Personal.LaterPapers
