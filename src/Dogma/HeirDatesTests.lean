import Dogma.HeirDatesBounds
import Dogma.HeirPortionTests

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
namespace Dogma.Personal.Transfer.Heirs.HeirPortion.Dates.Trials
open Heirs.Tests (x c)
open History.Tests (base forty two both zero sixty)
open Single.Tests (rates)



def d7 : Item Delivery := ⟨71,11,⟨1,1⟩,⟨7,0,1,.money 1,5⟩⟩
def d8 : Item Delivery := ⟨81,11,⟨1,0⟩,⟨8,0,1,.money 1,28⟩⟩
def p8 : Item Delivery := ⟨82,11,⟨3,3⟩,⟨100,2,1,.money 1,5⟩⟩
def p7 : Item Delivery := ⟨72,11,⟨3,5⟩,⟨100,2,1,.money 1,3⟩⟩
def pay7 (n : Nat) : Item Delivery := ⟨73,11,⟨3,6⟩,⟨100,2,1,.money 1,n⟩⟩
def at6 : Moment := ⟨3,6⟩
def b8 : History.Line := ⟨{two.file with debt := loan 8 30},rates⟩
def capBoth (n paid : Nat) : Promise.Cover := {(both paid) with
  catalogue := [loan 7 50,loan 8 30],
  guaranty := {(both paid).guaranty with totalPaymentLimit := some n}}
def t2 : Moment := ⟨3,2⟩
def t4 : Moment := ⟨3,4⟩
def t5 : Moment := ⟨3,5⟩
def line7 (atDefault : Moment) : History.Line :=
  ⟨{x.file with defaultAt := some atDefault},rates⟩
def before7 (s d : Moment) : HeirPortion.Input :=
  ⟨{base with
    main := line7 d, second := some b8, cover := capBoth 40 2,
    direct := [d7], start := s, cut := t4, book := [(8,p8)],
    entries := [Single.record (Promise.Receipts.remaining b8.source 1 28) p8 2]},[d8],none⟩
def book7 (s d : Moment) : HeirPortion.Input :=
  {before7 s d with h := {(before7 s d).h with
    cover := capBoth 40 5, cut := t5, book := [(8,p8),(7,p7)],
    entries := [Single.record (Promise.Receipts.remaining b8.source 1 28) p8 2,Single.record x p7 3]}}
def same := book7 t2 t2
def my8 := {p8 with what := {p8.what with forKey := 101}}
def cap8 : Promise.Cover := {c with
  catalogue := [b8.source.debt], spent := 2,
  guaranty := {c.guaranty with scope := .specified 8, id := 101, totalPaymentLimit := some 2}}
def splitCase : HeirPortion.Input := {same with
  separate := some cap8,
  h := {same.h with
        cover := {c with
         spent := 3,
         guaranty := {c.guaranty with totalPaymentLimit := some 40}},
        book := [(8,my8),(7,p7)],entries := [Single.record (Promise.Receipts.remaining b8.source 1 28) my8 2,Single.record x p7 3]}}

def lateCase := book7 t2 t4
def separate := {splitCase with h := {splitCase.h with main := line7 t4}}
def observe (a : Input) (n : Nat) := answer a forty.shape none at6 7 (pay7 n)
def numbers (a : Input) (n : Nat) :=
  (observe a n).title.map fun r => (r.2.successor.units,r.2.held,r.1.excessP)

theorem staggered :
    check lateCase = false ∧ check (book7 t4 t4) = false ∧
    audit lateCase = true ∧ point lateCase 7 = t4 ∧ point lateCase 8 = t2 ∧
    replay lateCase ⟨0,0⟩ lateCase.h.book = some lateCase.h.entries ∧
    History.prior lateCase.h = ⟨3,2⟩ ∧
    observe lateCase 41 =
      ⟨true,some ⟨1,2,100,7,.money 1,35⟩,
        some (⟨⟨7,0⟩,0,6⟩,⟨7,{loan 7 35 with creditor := 2},rates,at6⟩),none⟩ ∧
    audit separate = true ∧ numbers separate 41 = some (37,5,4) := by
  repeat' first | apply And.intro | rfl

theorem amount (q left extra : Nat) :
    (∃ w z, passAt lateCase forty.shape at6 7 (pay7 41) = some (w,z) ∧
      z.successor.units = q ∧ z.held = left ∧ w.excessP = extra) ↔
    q = 35 ∧ left = 7 ∧ extra = 6 := by
  have v : Valid lateCase := (audit_iff _).mp rfl
  have ready : Payable lateCase forty.shape at6 7 (pay7 41) :=
    ((passAt_iff lateCase forty.shape at6 7 (pay7 41) ⟨⟨7,0⟩,0,6⟩ ⟨7,{loan 7 35 with creditor := 2},rates,at6⟩).mp rfl).1
  rw [share_iff,and_iff_right ready,amounts_iff _ _ _ _ _ v]
  change q = 35 ∧ q + left = 42 ∧ q + extra = 41 ↔ _
  omega

theorem neighbors :
    numbers lateCase 0 = none ∧ numbers lateCase 34 = some (34,8,0) ∧
    numbers lateCase 35 = some (35,7,0) ∧ numbers lateCase 36 = some (35,7,1) ∧
    numbers same 41 = numbers lateCase 41 ∧
    (answer lateCase forty.shape (some forty) at6 7 (pay7 41)).detail.map
      (fun d => (d.rightOfSurety,d.direct,d.available,d.leastLoss)) = some (38,5,40,0) ∧
    (answer lateCase zero.shape (some zero) at6 7 (pay7 41)).barred = true ∧
    (answer lateCase sixty.shape (some sixty) at6 7 (pay7 41)).request =
      (observe lateCase 41).request := by
  repeat' first | apply And.intro | rfl

def repeated := {p7 with uid := p8.uid}
def double : Input :=
  {lateCase with h := {lateCase.h with
    book := [(8,p8),(7,repeated)],
    entries := [Single.record (Promise.Receipts.remaining b8.source 1 28) p8 2,
      Single.record x repeated 3]}}
def noDate : Input :=
  {lateCase with h := {lateCase.h with main := ⟨{x.file with defaultAt := none},rates⟩}}
def shifted : Input :=
  {lateCase with h := {lateCase.h with book := [(7,p8),(7,p7)]}}
def understated : Input :=
  {lateCase with h := {lateCase.h with cover := capBoth 40 3}}

theorem reject :
    audit (book7 t2 t5) = false ∧ audit (book7 t2 at6) = false ∧
    audit (book7 t4 t4) = false ∧ audit noDate = false ∧
    audit shifted = false ∧ audit understated = false ∧
    replay double ⟨0,0⟩ double.h.book = some double.h.entries ∧ audit double = false ∧
    (observe double 41).barred = true ∧ (observe double 41).title = none ∧
    passAt lateCase forty.shape at6 7 {pay7 41 with uid := p8.uid} = none ∧
    passAt lateCase forty.shape at6 8 (pay7 41) = none ∧
    passAt lateCase forty.shape at6 7 {pay7 41 with time := t5} = none ∧
    passAt lateCase forty.shape at6 7
      {pay7 41 with what := {(pay7 41).what with recipient := 4}} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Heirs.HeirPortion.Dates.Trials
