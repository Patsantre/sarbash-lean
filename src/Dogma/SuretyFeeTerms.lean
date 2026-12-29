import Dogma.PactMotiveReward
import Dogma.ExchangeTrigger




set_option autoImplicit false
namespace Dogma.SuretyFee
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)
open Exchange.Dependency (Term fits)




structure Row where
  duty : Bond
  target : Key
  gate : Term
  deriving DecidableEq, Repr



structure Sheet where
  deal : Deal
  cash : Option Row
  kinds : List Row
  deriving DecidableEq, Repr

structure File where
  doc : Writing
  lender : Sheet
  surety : Sheet

  exhaustive : Bool
  deriving DecidableEq, Repr

def Sheet.amount (s : Sheet) := s.cash.map (fun r => r.duty.units)
def Sheet.rows (s : Sheet) := s.cash.toList ++ s.kinds



def localRow (w : Writing) (p : Plan) (d : Deal) (r : Row) :=
  let a := r.duty
  a.deal == d && a.source == (basis w).deed && r.target == (basis w).deed &&
  a.key != r.target && a.key != p.goods.key && a.key != p.price.key &&
  a.basis == .agreement && a.conduct == .doAct &&
  a.debtor == p.price.creditor && a.creditor == (basis w).third &&
  fits a.key r.gate

def Local (w : Writing) (p : Plan) (d : Deal) (r : Row) : Prop :=
  let a := r.duty
  a.deal = d ∧ a.source = (basis w).deed ∧ r.target = (basis w).deed ∧
  a.key ≠ r.target ∧ a.key ≠ p.goods.key ∧ a.key ≠ p.price.key ∧
  a.basis = .agreement ∧ a.conduct = .doAct ∧
  a.debtor = p.price.creditor ∧ a.creditor = (basis w).third ∧
  fits a.key r.gate = true

theorem local_iff (w p d r) : localRow w p d r = true ↔ Local w p d r := by
  simp [Local,localRow,and_assoc]

def natural : Object → Bool
  | .thing _ | .work _ | .service _ => true
  | _ => false

theorem natural_iff (o) : natural o = true ↔
    ∃ i, o = .thing i ∨ o = .work i ∨ o = .service i := by
  cases o <;> simp [natural]

def fresh : List Row → Bool
  | [] => true
  | r :: rs => rs.all (fun u => r.duty.key != u.duty.key) && fresh rs

def Unique : List Row → Prop
  | [] => True
  | r :: rs => (∀ u ∈ rs, r.duty.key ≠ u.duty.key) ∧ Unique rs

theorem fresh_iff (rs) : fresh rs = true ↔ Unique rs := by
  induction rs with
  | nil => simp [fresh,Unique]
  | cons r rs ih => simp [fresh,Unique,List.all_eq_true,ih]



def consistent (f : File) (p : Plan) : Bool :=
  let s := f.lender
  s == f.surety && s.deal != p.price.deal &&
  s.amount.getD 0 == (basis f.doc).consideration &&
  s.rows.all (localRow f.doc p s.deal) &&
  fresh s.rows &&
  s.cash.toList.all (fun r => r.duty.object == .money p.currency) &&
  s.kinds.all (fun r => natural r.duty.object && decide (0 < r.duty.units)) &&
  p.price.object == .money p.currency

def Consistent (f : File) (p : Plan) : Prop :=
  let s := f.lender
  s = f.surety ∧ s.deal ≠ p.price.deal ∧
  s.amount.getD 0 = (basis f.doc).consideration ∧
  (∀ r ∈ s.rows, Local f.doc p s.deal r) ∧
  Unique s.rows ∧
  (∀ r ∈ s.cash.toList, r.duty.object = .money p.currency) ∧
  (∀ r ∈ s.kinds, (∃ i, r.duty.object = .thing i ∨ r.duty.object = .work i ∨
                           r.duty.object = .service i) ∧ 0 < r.duty.units) ∧
  p.price.object = .money p.currency

theorem consistent_iff (f p) : consistent f p = true ↔ Consistent f p := by
  simp [consistent,Consistent,List.all_eq_true,local_iff,natural_iff,fresh_iff,and_assoc]


def check (f : File) (p : Plan) (t : Moment) :=
  PactMotive.check f.doc p t && consistent f p

def Agreed (f : File) (p : Plan) (t : Moment) :=
  PactMotive.Signed f.doc p t ∧ Consistent f p

theorem check_iff (f p t) : check f p t = true ↔ Agreed f p t := by
  rw [check,Bool.and_eq_true,PactMotive.check_iff,consistent_iff,Agreed]



def quotation (f : File) (p : Plan) (t : Moment) : Option (Option Nat) :=
  if check f p t then some f.lender.amount else none

theorem quotation_iff (f p t a) :
    quotation f p t = some a ↔ Agreed f p t ∧ f.lender.amount = a ∧ f.surety.amount = a := by
  by_cases h : Agreed f p t
  · simp [quotation,check_iff,h,h.2.1]
  · simp [quotation,check_iff,h]

theorem rejection_iff (f p t) :
    quotation f p t = none ↔ ¬ PactMotive.Signed f.doc p t ∨ ¬ Consistent f p := by
  by_cases h : PactMotive.Signed f.doc p t <;> simp [quotation,check_iff,Agreed,h]

theorem different (f p t) (h : f.lender.amount ≠ f.surety.amount) :
    quotation f p t = none := by
  exact (rejection_iff ..).mpr (.inr fun c => h (congrArg Sheet.amount c.1))



theorem ordinary_iff (f p t) (h : Consistent f p) :
    PactMotive.confirm f.doc p t = some .ordinary ↔
      quotation f p t = some none ∨ quotation f p t = some (some 0) := by
  rw [PactMotive.confirm_iff,quotation_iff,quotation_iff]
  have eq := h.2.2.1
  constructor
  · rintro ⟨ok,z,_⟩
    have m := eq.trans z
    cases k : f.lender.amount with
    | none => exact .inl ⟨⟨ok,h⟩,rfl,by rw [← h.1,k]⟩
    | some n =>
      rw [k] at m
      change n = 0 at m
      subst n
      exact .inr ⟨⟨ok,h⟩,rfl,by rw [← h.1,k]⟩
  · rintro (⟨⟨ok,_⟩,k,_⟩ | ⟨⟨ok,_⟩,k,_⟩) <;>
      have z : (basis f.doc).consideration = 0 := by rw [← eq,k]; rfl
    · exact ⟨ok,z,by rw [← ok.1,z]⟩
    · exact ⟨ok,z,by rw [← ok.1,z]⟩

theorem positive_iff (f p t n) (h : Consistent f p) (pos : 0 < n) :
    quotation f p t = some (some n) ↔
    PactMotive.confirm f.doc p t = some (.stipulated p.price.creditor (basis f.doc).third n) := by
  rw [quotation_iff,PactMotive.confirm_iff]
  have eq := h.2.2.1
  constructor
  · rintro ⟨⟨ok,_⟩,k,_⟩
    have z : (basis f.doc).consideration = n := by rw [← eq,k]; rfl
    exact ⟨ok,rfl,rfl,pos,z,by rw [← ok.1,z]⟩
  · rintro ⟨ok,_,_,_,m,_⟩
    have k : f.lender.amount = some n := by
      have z := eq.trans m
      cases a : f.lender.amount <;> rw [a] at z
      · exact False.elim (Nat.ne_of_gt pos z.symm)
      · exact congrArg some z
    exact ⟨⟨ok,h⟩,k,by rw [← h.1,k]⟩

end Dogma.SuretyFee
