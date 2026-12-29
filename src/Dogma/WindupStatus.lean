import Dogma.WindupBalance


set_option autoImplicit false
namespace Dogma.Windup.Security.Dossier

structure Reply where
  basis : Step
  closed : Option Nat
  preserved : Option Nat
  deriving DecidableEq, Repr

def why (q : Book) (c s : Moment) (e : Evidence) :=
  if valid q && q.entry.entity==Mortal.party q.obligation .debtor then
    ordinary q.entry c s e else .invalid

def report (v : Personal.End.Reading) (z : Coverage) (ds : List Personal.End.Demand)
    (c s : Moment) (e : Evidence) : Reply :=
  let amount := writeOff z.book .debtor c s e
  ⟨why z.book c s e, amount,
   if amount.isSome && link z then some (covered v z ds c s) else none⟩

theorem ended (q c s e) : why q c s e=.ended ↔
    Record q ∧ q.entry.entity=Mortal.party q.obligation .debtor ∧ Closed q.entry c s ∧ e=.yes := by
  have step (b : Bool) (x : Step) :
      (if b then x else .invalid)=.ended ↔ b=true ∧ x=.ended := by cases b <;> simp
  unfold why
  rw [step]
  simp [records,normal,and_assoc]

theorem amount (v z ds c s e n) :
    (report v z ds c s e).closed = some n ↔
    (report v z ds c s e).basis=.ended ∧ (atClose z.book).credited+n=z.book.obligation.units := by
  change writeOff z.book .debtor c s e=some n ↔ why z.book c s e=.ended ∧ _
  rw [ended]
  constructor
  · intro h
    obtain ⟨r,p,z,g,_⟩ := (ceased ..).mp h
    exact ⟨⟨r,p,z,g⟩,conservation _ _ _ _ _ _ h⟩
  rintro ⟨⟨a,b,d,g⟩,sum⟩
  rw [writeOff]
  have ready := (normal ..).mpr ⟨d,g⟩
  have law := (settle_iff _ _ (atClose z.book)).mp rfl
  have balance : (rest z.book).units = n := by
    change (atClose z.book).openAmount=n
    change Balances z.book.obligation.units _ (atClose z.book) at law
    unfold Balances at law
    omega
  simp [records,a,b,ready,balance]

theorem exception_iff (v z ds c s e n) :
    (report v z ds c s e).preserved=some n ↔
    (∃ k, (report v z ds c s e).closed=some k) ∧ link z=true ∧ covered v z ds c s=n := by
  cases h : writeOff z.book .debtor c s e <;> simp [report,h]

theorem unknown (v z ds c s e)
    (h : (report v z ds c s e).basis≠.ended) :
    (report v z ds c s e).preserved=none := by
  cases u : (report v z ds c s e).preserved with
  | none => rfl
  | some n =>
    obtain ⟨⟨k,d⟩,_⟩ := (exception_iff ..).mp u
    exact False.elim (h ((amount ..).mp d).1)

open Tests
open Mortal.Tests (day)
def trial (z:=backing) (xs:=[petition 1]) (s:=cut) (e:=Evidence.yes) :=
  report {} z xs (day 13) s e

set_option maxHeartbeats 4200000
theorem cases :
    trial backing [petition 1] (day 13)=⟨.needFacts,none,none⟩ ∧
    trial backing [petition 1] (day 14)=⟨.ended,some 7,some 5⟩ ∧
    trial backing [petition 1] cut .unknown=⟨.needFacts,none,none⟩ ∧
    trial backing [petition 1] cut .no=⟨.special,none,none⟩ ∧
    trial {backing with book:={debtor with entry:={debtor.entry with proof:=.unknown}}}=
      ⟨.needFacts,none,none⟩ ∧
    trial {backing with book:={debtor with entry:={debtor.entry with kind:=.reorganization}}}=
      ⟨.stays,none,none⟩ ∧
    trial backing []=⟨.ended,some 7,some 0⟩ ∧
    trial backing [petition 3]=⟨.ended,some 7,some 0⟩ ∧
    trial {backing with currency:=2}=⟨.ended,some 7,none⟩ ∧
    trial {backing with book:=enough}=⟨.ended,some 0,some 0⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Security.Dossier
