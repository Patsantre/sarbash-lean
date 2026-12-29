import Dogma.PlaceRules
import Dogma.LoanHistory


set_option autoImplicit false
namespace Dogma.Venue.Loan
open Bilateral.History
structure File where
  contract : DealFile
  due : Moment
  borrowerHome : Nat
  lenderHome : Nat
  terms : Standard.Places
  offered : Nat
  demand : Demand
  required : Nat
  deriving Repr, DecidableEq

def facts (f : File) (b : Bond) : Case :=
  ⟨b,f.contract.issue.time,.individual f.borrowerHome,.individual f.lenderHome,
   ⟨f.terms,none⟩,.cash⟩

def places (f : File) (b : Bond) := answers .quote .all false (facts f b)

def response (f : File) (b : Bond) :=
  (decide (f.offered ∈ places f b), b.matches f.demand && decide (f.required ∈ places f b))

def address (f : File) : Option (Bool × Bool) := do
  let b ← atIssue .exactAmount f.contract f.due
  if (places f b).isEmpty then none else some (response f b)

theorem available (f a) :
    address f = some a ↔ ∃ b, Origin .exactAmount f.contract f.due b ∧
      places f b ≠ [] ∧ response f b = a := by
  simp only [← origin_iff,address]
  cases atIssue .exactAmount f.contract f.due with
  | none => simp
  | some b =>
    cases h : places f b <;> simp [h,List.isEmpty]

theorem ask (f b) : (response f b).2 = true ↔
    Owes b f.demand.against f.demand.byWhom f.demand.conduct f.demand.object f.demand.quantity ∧
    Legal .quote .all false (facts f b) f.required := by
  simp [response,demand_iff,places,answers_iff]

theorem gap (f b) (kind : Foreign.cashBond b = true) (g : Standard.Gap f.terms) :
    places f b = [f.lenderHome] := by
  simp [places,answers,alternatives,facts,isKind,kind,specific,
    (Standard.empty_places _).mpr g,fallback,Link.address,List.isEmpty,List.filter]

theorem two (f b) (born : atIssue .exactAmount f.contract f.due = some b)
    (kind : Foreign.cashBond b = true) (g : Standard.Gap f.terms) :
    address f = some (decide (f.offered = f.lenderHome),
      b.matches f.demand && decide (f.required = f.lenderHome)) := by
  simp [address,born,response,gap f b kind g,List.isEmpty]

def book : File :=
  ⟨⟨some ⟨9,2,⟨1,0⟩,⟨20,10,1,100⟩⟩,7,⟨5,2,⟨1,1⟩,⟨7,20,10,.money 1,100⟩⟩⟩,
   ⟨3,0⟩,11,22,Standard.nowhere,11,⟨20,10,.doAct,.money 1,100⟩,22⟩

theorem proposals :
    address book = some (false,true) ∧
    address {book with offered := 22} = some (true,true) ∧
    address {book with lenderHome := 11, required := 11} = some (true,true) ∧
    address {book with required := 11} = some (false,false) ∧
    address {book with offered := 22, demand := {book.demand with against := 99}} =
      some (true,false) := by decide

theorem conditions :
    address {book with terms := {book.terms with contract := some 11}} = some (true,false) ∧
    address {book with terms := {book.terms with contract := some 11, nature := some 22}} = none ∧
    address {book with contract := {book.contract with key := 71}} = none ∧
    address {book with due := ⟨1,0⟩} = none := by decide

end Dogma.Venue.Loan
