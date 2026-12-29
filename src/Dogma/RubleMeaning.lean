import Dogma.CurrencyReceipt
import Dogma.CurrencyGap



set_option autoImplicit false
namespace Dogma.Currency.Text

inductive Measure where
  | ruble | reference (u : Unit)
  deriving Repr, DecidableEq

structure Words where
  measure : Measure
  payable : Medium
  instrument : PaymentKind
  byLaw : Clause := {}
  byAgreement : Clause := {}
  deriving Repr, DecidableEq

inductive Dossier where
  | ordinary
  | unknown
  | explicit (w : Words)
  deriving Repr, DecidableEq

def domain : Dossier → Option ClauseKind
  | .ordinary => some .domestic
  | .unknown => none
  | .explicit w =>
    match w.measure,w.payable with
    | .ruble,.rubles => some .domestic
    | .reference u,.rubles => some (.equivalent u w.byLaw w.byAgreement)
    | .reference (.foreign i),.fx j =>
      if i==j then some (.effective j w.instrument) else none
    | _,_ => none

def expression (c : ClauseKind) :=
  ((denomination c).isNone, dueIn c == .rubles)

theorem nominal (c : ClauseKind) : (expression c).1=true ↔ c=.domestic := by
  cases c <;> simp [expression,denomination]
theorem applies (c : ClauseKind) : (expression c).2=true ↔
    c=.domestic ∨ ∃ u l a, c=.equivalent u l a := by simp [expression,difference]

theorem twoSenses (c : ClauseKind) :
    (expression c).1≠(expression c).2 ↔ ∃ u l a, c=.equivalent u l a := by
  cases c <;> simp [expression,denomination,dueIn]

theorem parsed (w : Words) (c : ClauseKind) (h : domain (.explicit w)=some c) :
    dueIn c=w.payable ∧
    ((denomination c).map Measure.reference).getD Measure.ruble = w.measure := by
  rcases w with ⟨m,p,i,l,a⟩
  cases m with
  | ruble => cases p <;> simp [domain] at h <;> subst c <;> exact ⟨rfl,rfl⟩
  | reference e =>
    cases p with
    | rubles => simp [domain] at h; subst c; exact ⟨rfl,rfl⟩
    | fx j =>
      cases e with
      | account => simp [domain] at h
      | foreign n =>
        by_cases g : n=j
        · subst n; simp [domain] at h; subst c; exact ⟨rfl,rfl⟩
        · simp [domain,g] at h

def collect (i : Interpretation) (t : Table) (d : Dossier) (c : Case)
    (g : Receipt.Posted) (s : Receipt.Scope) : Option Account :=
  if domain d==some c.clause && c.debtor != c.creditor then
    match c.clause with
    | .effective .. => Receipt.verify .required c s (some g)
    | _ => settlement i t c g.transfer
  else none

theorem rubleCase (i t c g s a) :
    collect i t .ordinary c g s=some a ↔ c.clause=.domestic ∧ c.debtor≠c.creditor ∧
    0<c.n ∧ g.transfer.time=c.time ∧ g.transfer.uid=c.ticket ∧
    Qualifies (owed c c.n) g.transfer ∧ Balances c.n g.transfer.what.units a := by
  cases h : c.clause <;> simp [collect,domain,h,event_iff]
  by_cases k : c.debtor=c.creditor
  · simp [k]
  cases e : c.n <;> simp [event_iff,calculate,h,k,e,amount]

theorem paidIn {i t d c g s a} (h : collect i t d c g s=some a) :
    domain d=some c.clause ∧ g.transfer.what.object=object (dueIn c.clause) := by
  unfold collect at h
  split at h
  · rename_i k
    have r := (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp k).1
    refine ⟨r,?_⟩
    split at h
    · obtain ⟨y,x,f,j,b,_⟩ := (Receipt.verify_iff ..).mp h
      cases j
      have ob := b.2.2.2.2.2.2.2.1.2.2.1.2.2.2.1.symm
      rw [b.1]
      exact ob
    · obtain ⟨_,_,_,_,a1,_⟩ := (event_iff ..).mp h
      exact a1.2.2.1.2.2.2.1.symm
  · contradiction

inductive Relation where
  | spouses | close | other
  deriving Repr, DecidableEq

inductive Context where
  | gift (donor recipient : Person) (tie : Relation)
  | account (holder institution : Person) (bank : Bool)
  | purchase (buyer seller : Person) (bank : Bool)
  | store (buyer seller : Person) (free : Bool)
  deriving Repr, DecidableEq

def exampleOf : Context → Option Illustration
  | .gift d k rel => if d != k && rel != .other then some .spousesOrCloseKin else none
  | .account d k b => if d != k && b then some .bankAccount else none
  | .purchase d k b => if d != k && b then some .purchaseAtBank else none
  | .store d k b => if d != k && b then some .dutyFree else none



def store (r : Context) (c : Case) (s : Receipt.Scope) (g : Receipt.Posted) :=
  if r==.store c.debtor c.creditor true then Receipt.verify .required c s (some g)
  else none

theorem shop (r c s g a) : store r c s g=some a ↔
    r=.store c.debtor c.creditor true ∧
    ∃ x f, Receipt.Accepted .required c s g x f ∧ Balances c.n g.transfer.what.units a := by
  by_cases e : r=.store c.debtor c.creditor true
  · simp [store,e,Receipt.verify_iff]
  · simp [store,e]

end Dogma.Currency.Text
