import Dogma.DestinationArchive



set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
namespace Dogma.Destination
open Components

structure Account where
  debt : Entry
  parts : Parts
  terms : Option Amount.Agreement
  deriving Repr, DecidableEq

def valid (es : List Entry) (x : Account) : Bool :=
  es.any (· == x.debt) && x.parts.total == x.debt.bond.units &&
    Foreign.money x.debt.bond.object

def inAccount (v : Amount.Reading) (es : List Entry) (r : Rule) (p : Payment)
    (s : Signal) (d : Departures) (x : Account) :=
  let out := report r p es s d
  if valid es x && out.unresolved.isNone then
    some (Amount.remains (Amount.rank v x.debt.bond x.terms none) x.parts
      (credited out.rows x.debt.bond.key))
  else none

def Posted (v : Amount.Reading) (es : List Entry) (out : Result) (x : Account) (z : Parts) :=
  x.debt ∈ es ∧ x.parts.total = x.debt.bond.units ∧ (∃ n, x.debt.bond.object = .money n) ∧
  out.unresolved = none ∧
  ∃ k y, Amount.Selected v x.debt.bond x.terms k ∧
    Amount.Applied k x.parts (credited out.rows x.debt.bond.key) y ∧ Amount.rest x.parts y = z

theorem account_iff (v : Amount.Reading) (es : List Entry) (r : Rule) (p : Payment)
    (s : Signal) (d : Departures) (x : Account) (z : Parts) :
    inAccount v es r p s d x = some z ↔ Posted v es (report r p es s d) x z := by
  unfold inAccount Posted
  dsimp only
  generalize report r p es s d = out
  have g : valid es x = true ↔ x.debt ∈ es ∧ x.parts.total = x.debt.bond.units ∧
      (∃ n, x.debt.bond.object = .money n) := by
    simp [valid,List.any_eq_true,Foreign.money_iff,and_assoc]
  have u : out.unresolved.isNone = true ↔ out.unresolved = none := by
    cases out.unresolved <;> simp
  simp only [Bool.and_eq_true,g,u,← Amount.rank_iff v x.debt.bond x.terms none,
    ← Amount.apply_iff,Amount.remains]
  split
  · next h =>
    rw [Bool.and_eq_true,g,u] at h
    constructor
    · intro e
      exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2,_,_,rfl,rfl,Option.some.inj e⟩
    · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩; rfl
  · next h =>
    rw [Bool.and_eq_true,g,u] at h
    exact ⟨(fun e => by cases e),fun e => False.elim
      (h ⟨⟨e.1,e.2.1,e.2.2.1⟩,e.2.2.2.1⟩)⟩

theorem individual (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures)
    (v : Amount.Reading) (x : Account) (z : Parts)
    (pool : Pool p es) (a : Share) (ha : a ∈ (report r p es s d).rows) (same : a.entry = x.debt)
    (hz : inAccount v es r p s d x = some z) :
    z.total + a.received = x.debt.bond.units := by
  have c := (conservation r p es s d).2 a ha
  have b := accurate (once r p es s d pool).unique a ha
  rw [same] at c b
  obtain ⟨_,k,_,_,o,y,_,m,t⟩ := (account_iff _ _ _ _ _ _ _ _).mp hz
  rw [b,← Amount.apply_iff] at m
  subst y z
  rw [show Amount.rest x.parts (Amount.applyPayment o x.parts a.received) =
    Amount.remains o x.parts a.received by rfl,Amount.balance,k]
  omega

def book (a : Entry) : Account := ⟨a,⟨10,20,70,0⟩,none⟩
def balances (s : Signal) :=
  let view := inAccount .fixedLast pair {} (paid 50) s usual
  (view (book firstDebt),view (book secondDebt))

def debtA (s : Signal) := (balances s).1.map Parts.capital

theorem loans :
    balances (named 8) = (some ⟨10,20,70,0⟩,some ⟨0,0,50,0⟩) ∧
    balances (named 7) = (some ⟨0,0,50,0⟩,some ⟨10,20,70,0⟩) ∧
    balances .absent = balances (named 7) ∧
    balances .unknown = (none,none) ∧
    Amount.remains {} ⟨20,40,140,0⟩ 50 = ⟨0,10,140,0⟩ ∧
    inAccount .fixedLast pair {} (paid 50) (named 8) usual
      (book {firstDebt with secured:=true}) = none ∧
    inAccount .fixedLast pair {} (paid 50) (named 8) usual
      {book firstDebt with parts:=⟨10,20,71,0⟩} = none := by
  repeat' first | apply And.intro | rfl

def sameNumbers : List Entry := pair.map fun e => {e with bond:={e.bond with object:=.thing 80}}

theorem noCrossPosting :
    credited (report {} (paid 50 (.thing 80)) sameNumbers (named 8) usual).rows 8 = 50 ∧
    inAccount .fixedLast pair {} (paid 50 (.thing 80)) (named 8) usual (book secondDebt) = none ∧
    inAccount .fixedLast sameNumbers {} (paid 50) (named 8) usual (book secondDebt) = none ∧
    inAccount .fixedLast pair {} {paid 50 with payee:=3} (named 8) usual (book secondDebt) = none ∧
    inAccount .fixedLast pair {} (paid 50 (.money 2)) (named 8) usual (book secondDebt) = none ∧
    inAccount .fixedLast pair {} (paid 50) (named 8) usual (book secondDebt) =
      some ⟨0,0,50,0⟩ := by
  repeat' first | apply And.intro | rfl


def merged (p : Payment) : Foundations.Remittance :=
  ⟨p.payer,p.payee,p.payer,p.units⟩
def aggregateInput (p : Payment) (es : List Entry) (_s : Signal) :=
  let t := p.whenPaid
  let h := Foundations.toLedger ⟨p.id,17,t,merged p⟩
  let i : Revision.Input :=
    ⟨⟨⟨⟨17,p.payee,p.payer,3,4,principal es,true⟩,t.day,
      [⟨1,17,1,1,.opened⟩,h]⟩,some t.day,OutsideRole.rules⟩,{},{}⟩
  Revision.Integrated.Tests.recorded i
def combined (s : Signal) := aggregateInput (paid 50) pair s

theorem same_cash (p : Payment) (es : List Entry) (s : Signal) :
    Foundations.money (aggregateInput p es s).input.story.raw.events =
      [⟨p.id,17,p.whenPaid,merged p⟩] := by rfl

theorem loss :
    (Revision.Integrated.evaluate (combined (named 8)) Revision.Integrated.strict).map
      (fun z => Amount.Bridge.totals z.answer.principal.book) = .ok (50,0,150,50,0) ∧
    combined (named 8) = combined (named 7) ∧
    ¬∃ f : Revision.Integrated.Request → Option Nat, ∀ s, f (combined s) = debtA s := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨f,h⟩
  have u : f (combined (named 8)) = some 70 := h (named 8)
  have v : f (combined (named 8)) = some 50 := h (named 7)
  rw [u] at v
  cases v

end Dogma.Destination
