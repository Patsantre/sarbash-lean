import Dogma.PromiseScope
import Dogma.Distinct


set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Promise

def selectedCover (c : Cover) (special : Option Descriptor) :=
  {c with words := terms c.guaranty.formation special c.words}

def handle (c : Cover) (special : Option Descriptor) (x : DebtBalance) (t : Moment) :=
  recover (selectedCover c special) x t

theorem statutoryRule (c s x t) (h : c.guaranty.formation = .byLaw true) :
    handle c (some s) x t = recover {c with words := s} x t := by
  simp [handle,selectedCover,terms,h]

theorem defaultRule (c s x t) (h : s = none ∨ contract c.guaranty.formation = true) :
    handle c s x t = recover c x t := by
  have same : terms c.guaranty.formation s c.words = c.words := by
    rcases h with rfl|yes
    · simp [terms]
    · exact (priority c.words c.words s c.guaranty.formation).2.2 yes
  simp [handle,selectedCover,same]

theorem selection {c x t u} (h : recover c x t = some u) :
    c.guaranty.scope = .specified x.file.debt.key ∨ c.guaranty.scope = .allExistingAndFuture := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,k⟩,_⟩ := (recover_iff ..).mp h
  exact k

theorem twoKeys {c x y t u v} (written : contract c.guaranty.formation = true)
    (a : recover c x t = some u) (b : recover c y t = some v)
    (different : x.file.debt.key ≠ y.file.debt.key) :
    c.guaranty.business = true ∧ ∃ n, c.guaranty.totalPaymentLimit = some n := by
  have defined := ((recover_iff ..).mp a).1.1.2.2.2.2
  rcases defined with ⟨k,eq⟩|⟨_,law|ok⟩
  · have i := selection a
    have j := selection b
    simp [eq] at i j
    exact False.elim (different (i.symm.trans j))
  · simp [law,contract] at written
  · exact ok



structure Schedule where
  deed : Key
  debtor : Person
  creditor : Person
  surety : Person
  effective : Nat
  signed : Moment
  debts : List Bond

def entryFor (d : Schedule) (x : DebtBalance) : Cover :=
  let i : Instrument :=
    {id:=d.deed,debtor:=d.debtor,creditor:=d.creditor,surety:=d.surety,
     formation:=.writtenAgreement, effectiveFrom:=d.effective,
     scope:=.specified x.file.debt.key,business:=false,totalPaymentLimit:=none}
  ⟨i,.keys [x.file.debt.key],d.debts,[],d.signed,0⟩

def namedDebt (d : Schedule) (x : DebtBalance) (t : Moment) :=
  if Many.distinct (d.debts.map Bond.key) && decide (x.file.debt ∈ d.debts) then
    recover (entryFor d x) x t else none

theorem named_iff (d x t r) : namedDebt d x t = some r ↔
    Many.Distinct (d.debts.map Bond.key) ∧ x.file.debt ∈ d.debts ∧
    Within (entryFor d x) x t ∧ 0 < x.due ∧
    r = ⟨d.creditor,d.surety,d.deed,x.file.debt.key,.money x.currency,x.due⟩ := by
  have guard (p : Bool) (a : Option Suit) : (if p then a else none) = some r ↔
      p = true ∧ a = some r := by cases p <;> simp
  unfold namedDebt
  rw [guard,recover_iff]
  simp [Many.distinct_iff,amount,prepare,entryFor,and_assoc]

namespace Window
def lawCover : Cover :=
  {both with guaranty := {bank with formation := .byLaw true,business := false,totalPaymentLimit := none}}
def listCover : Schedule := ⟨100,0,1,2,1,a,[old.debt,fresh.debt]⟩
def usingStatute (x : File) (d : Option Descriptor) :=
  (handle lawCover d (owed x) ⟨3,3⟩).map Suit.qty
def usingList (x : File) (s := listCover) :=
  (namedDebt s (owed x) ⟨3,3⟩).map Suit.qty
theorem compared :
    usingStatute old none = none ∧ usingStatute fresh none = none ∧
    usingStatute old (some (.keys [7,8])) = some 70 ∧
    usingStatute fresh (some (.keys [7,8])) = some 80 ∧
    usingStatute fresh (some (.keys [7])) = none ∧
    actual lawCover.guaranty [x,y] [] = some 150 ∧
    usingList old = some 70 ∧ usingList fresh = some 80 ∧
    usingList fresh {listCover with debts := [old.debt]} = none ∧
    usingList fresh {listCover with debts := [fresh.debt,fresh.debt]} = none ∧
    usingList {fresh with debt := {fresh.debt with units := 81}} = none ∧
    ask names old = some 70 ∧ ask names fresh = none := by
  repeat' first | apply And.intro | rfl
end Window
end Dogma.Personal.Promise
