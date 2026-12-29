import Dogma.PledgeHeirBalance
import Dogma.PromiseDelivered
import Obligations.SuretyChange




set_option autoImplicit false
namespace Dogma.ContinuationThing
open Personal Personal.Promise Personal.Transfer.Inheritance.File
open Personal.Transfer.Collateral.Damage
open Current



inductive Measure where
  | individual
  | lot
  deriving DecidableEq, Repr

inductive Event where
  | death (record : Data)
  | company (record : Company.Record)
  | other (assignment : Obligations.Surety.Change.Transfer Person)



inductive PromiseForm where
  | ordinary
  | material (clause : Natural.Terms)
  deriving DecidableEq, Repr

def PromiseForm.kind : PromiseForm → Kind
  | .ordinary => .ordinary
  | .material _ => .inKind



structure History where
  i : Input
  subject : Bond
  event : Event
  measure : Measure
  form : PromiseForm
  cut : Moment
  xs : Ledger.Payments

namespace History
def original (h : History) := h.i.file.payment.primary.b
def deed (h : History) := h.i.file.payment.i
def title (h : History) (p : Party) := (recipient h.i p).file.payment.primary.b
def first (h : History) := volume h.original h.cut h.xs.prior
def last (h : History) (p : Party) := volume (h.title p) h.cut h.xs.later

theorem title_eq (h : History) (p) :
    h.title p = {h.original with debtor := p.now} := (unchanged h.i p).2.2.2
end History




def locate (h : History) : Option Party :=
  match h.event with
  | .death e =>
    if e.paid.isEmpty &&
       (Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true).isSome
    then some (heir e) else none
  | .company x => (Company.select h.i x h.cut).bind fun q =>
    if x.ordinary && (x.form != .conversion || q == h.original.debtor)
    then some (Company.atChange x q) else none
  | .other _ => none

def Authority (h : History) (p : Party) : Prop :=
  match h.event with
  | .death e => e.paid = [] ∧
      Principal.Basis (Ledger.estate h.i e h.xs) e.accepted h.cut e.known ∧ p = heir e
  | .company x => ∃ q, Company.One h.i x h.cut q ∧ x.ordinary = true ∧
      (x.form = .conversion → q = h.original.debtor) ∧ p = Company.atChange x q
  | .other _ => False

theorem estate_iff (h : History) (e : Data) :
    (Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true).isSome = true ↔
    Principal.Basis (Ledger.estate h.i e h.xs) e.accepted h.cut e.known := by
  let f := Ledger.estate h.i e h.xs
  have role : f.role = .debtor := rfl
  constructor
  · intro ok
    cases a : Mortal.acquire f e.accepted h.cut e.known true with
    | none =>
      change (Mortal.acquire f e.accepted h.cut e.known true).isSome = true at ok
      rw [a] at ok
      contradiction
    | some b => exact ((Principal.inherited_iff ..).mp ⟨role,a⟩).1
  · intro basis
    have pass := ((Principal.inherited_iff f e.accepted h.cut e.known _).mpr ⟨basis,rfl⟩).2
    rw [show Ledger.estate h.i e h.xs = f from rfl,pass]
    rfl

theorem locate_iff (h p) : locate h = some p ↔ Authority h p := by
  cases u : h.event with
  | death e =>
    have empty : e.paid.isEmpty = true ↔ e.paid = [] := by cases e.paid <;> simp [List.isEmpty]
    simp [locate,Authority,u,empty,estate_iff,and_assoc,eq_comm (a:=p)]
  | company x =>
    have test (q : Person) :
        (x.form != .conversion || q == h.original.debtor) = true ↔
          (x.form = .conversion → q = h.original.debtor) := by
      by_cases a : x.form = .conversion <;> simp [a]
    cases g : Company.select h.i x h.cut <;>
      simp [locate,Authority,u,←Company.exactParty,g,test,and_assoc,eq_comm (a:=p)]
  | other => simp [locate,Authority,u]

def shape (h : History) : Bool :=
  (match h.original.object with | .thing _ => true | _ => false) &&
  (h.measure == .lot || h.original.units == 1)

def Shape (h : History) :=
  (∃ k, h.original.object = .thing k) ∧
  (h.measure = .individual → h.original.units = 1)

theorem shape_iff (h) : shape h = true ↔ Shape h := by
  cases m : h.measure <;> cases k : h.original.object <;> simp [shape,Shape,m,k]



def backs (h : History) : Bool :=
  match h.form with
  | .ordinary => h.deed.covers .damages &&
      h.deed.totalPaymentLimit.all (fun n => decide (h.i.file.payment.alreadySpent < n))
  | .material a => h.deed.covers .principal && a.agreed == .yes && a.possible == .yes &&
      h.deed.totalPaymentLimit.isNone && h.i.file.payment.alreadySpent == 0

def Supports (h : History) : Prop :=
  match h.form with
  | .ordinary => h.deed.covers .damages = true ∧
      ∀ lim, h.deed.totalPaymentLimit = some lim → h.i.file.payment.alreadySpent < lim
  | .material a => h.deed.covers .principal = true ∧ a.agreed = .yes ∧ a.possible = .yes ∧
      h.deed.totalPaymentLimit = none ∧ h.i.file.payment.alreadySpent = 0

theorem backs_iff (h) : backs h = true ↔ Supports h := by
  cases f : h.form <;> cases l : h.deed.totalPaymentLimit <;>
    simp [backs,Supports,f,l,Option.all,and_assoc]

def check (h : History) (p : Party) :=
  h.subject == h.original &&
  h.i.data.catalogue.filter (fun b => b.key == h.original.key) == [h.original] &&
  h.deed.id != h.original.key && shape h &&
  contract h.deed.formation && h.deed.route == .solidary && backs h &&
  h.i.offer.isNone && h.i.facts.starts.earlier p.event &&
  h.cut.earlier h.i.file.payment.move.date && allowed h.i p h.cut &&
  Denial.dated h.i &&
  h.i.data.defaultAt.all (fun d => h.i.file.payment.primary.terms.due.through d) &&
  Ledger.valid h.i p (h.title p) h.cut h.xs

def Facts (h : History) (p : Party) :=
  h.subject = h.original ∧
  h.i.data.catalogue.filter (fun b => b.key == h.original.key) = [h.original] ∧
  h.deed.id ≠ h.original.key ∧ Shape h ∧
  contract h.deed.formation = true ∧ h.deed.route = .solidary ∧ Supports h ∧
  h.i.offer = none ∧ h.i.facts.starts.earlier p.event = true ∧
  h.cut.earlier h.i.file.payment.move.date = true ∧ Ready h.i p h.cut ∧
  Denial.Chronology h.i ∧
  (∀ d, h.i.data.defaultAt = some d → h.i.file.payment.primary.terms.due.through d = true) ∧
  Ledger.Accurate h.i p (h.title p) h.cut h.xs

theorem check_iff (h p) : check h p = true ↔ Facts h p := by
  have no : h.i.offer.isNone = true ↔ h.i.offer = none := by cases h.i.offer <;> simp
  have dates : h.i.data.defaultAt.all (fun d => h.i.file.payment.primary.terms.due.through d) = true ↔
      ∀ d, h.i.data.defaultAt = some d → h.i.file.payment.primary.terms.due.through d = true := by
    cases h.i.data.defaultAt <;> simp [Option.all]
  simp only [check,Facts,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,shape_iff,backs_iff,
    no,allowed_iff,Denial.dated_iff,dates,Ledger.valid_iff,and_assoc]



structure Result where
  original : Bond
  party : Party
  instrument : Key
  surety : Person
  kind : Kind
  upon : Nat
  left : Nat
  deriving Repr, DecidableEq

def Result.current (z : Result) := {z.original with debtor := z.party.now, units := z.left}

def total (h : History) (p : Party) : Result :=
  let q := h.original.units - h.first
  ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,q,q - h.last p⟩

def review (h : History) : Option Result := do
  let p ← locate h
  if check h p && decide (h.first < h.original.units ∧ h.first + h.last p ≤ h.original.units)
  then some (total h p) else none



def Balance (h : History) (p : Party) (upon left : Nat) :=
  ∃ a b, Received h.original h.cut h.xs.prior a ∧
    Received {h.original with debtor := p.now} h.cut h.xs.later b ∧
    0 < upon ∧ a + upon = h.original.units ∧ b + left = upon

def Permitted (h : History) (z : Result) :=
  Authority h z.party ∧ Facts h z.party ∧
  z.original = h.original ∧ z.instrument = h.deed.id ∧ z.surety = h.deed.surety ∧
  z.kind = h.form.kind ∧ Balance h z.party z.upon z.left

theorem balance_iff (h p n q) : Balance h p n q ↔
    0 < n ∧ h.first + n = h.original.units ∧ h.last p + q = n := by
  simp only [Balance,←received_iff,←History.title_eq,History.first,History.last,
    exists_eq_left']
  constructor
  · rintro ⟨a,b,rfl,rfl,g⟩
    exact g
  · exact fun g => ⟨_,_,rfl,rfl,g⟩

theorem review_iff (h z) : review h = some z ↔ Permitted h z := by
  obtain ⟨b,w,id,s,k,n,q⟩ := z
  simp only [Permitted,←locate_iff,←check_iff,balance_iff,review]
  cases r : locate h with
  | none => simp
  | some p =>
    simp only [bind,Option.bind,Option.some.injEq]
    by_cases pw : p = w
    · subst p
      cases g : check h w <;> simp [total,g,eq_comm (a:=h.original),
        eq_comm (a:=h.deed.id),eq_comm (a:=h.deed.surety),eq_comm (a:=h.form.kind)]
      constructor
      · rintro ⟨bounds,x,y,u,v,a,d⟩
        exact ⟨x,y,u,v,by omega⟩
      · rintro ⟨x,y,u,v,pos,a,d⟩
        exact ⟨by omega,x,y,u,v,by omega⟩
    · simp [total,pw]

theorem refused_iff (h) : review h = none ↔
    ¬ ∃ p n q, Authority h p ∧ Facts h p ∧ Balance h p n q := by
  constructor
  · rintro no ⟨p,n,q,a,f,b⟩
    have yes := (review_iff h ⟨h.original,p,h.deed.id,h.deed.surety,h.form.kind,n,q⟩).mpr
      ⟨a,f,rfl,rfl,rfl,rfl,b⟩
    rw [no] at yes
    contradiction
  · intro no
    cases e : review h with
    | none => rfl
    | some z =>
      obtain ⟨a,f,_,_,_,_,b⟩ := (review_iff ..).mp e
      exact (no ⟨_,_,_,a,f,b⟩).elim



def preserved (h : History) :=
  (review h).bind fun z => if 0 < z.left then some z else none

theorem preserved_iff (h z) :
    preserved h = some z ↔ Permitted h z ∧ 0 < z.left := by
  rw [←review_iff]
  unfold preserved
  cases review h with
  | none => simp
  | some y =>
    simp only [bind,Option.bind,Option.some.injEq]
    split
    · rename_i pos
      rw [Option.some.injEq]
      exact ⟨fun e => ⟨e,e ▸ pos⟩, And.left⟩
    · rename_i no
      exact iff_of_false (by simp) (fun ⟨e,pos⟩ => no (e.symm ▸ pos))

theorem unique {h x y} (hx : Permitted h x) (hy : Permitted h y) : x = y :=
  Option.some.inj (((review_iff ..).mpr hx).symm.trans ((review_iff ..).mpr hy))

end Dogma.ContinuationThing
