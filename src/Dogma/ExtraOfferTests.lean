import Dogma.ExtraOfferResult
import Dogma.BeforeOrderTests

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

namespace Dogma.Foreign.PartialDefence.Before.ExtraOffer.Tests
open Actor PersonalOffer
open Before.Tests (debt offer direction onOrder reaction order book ask extra plus pact41)

def now := book order ⟨5,3⟩
def no := reaction .decline
def sized (n : Nat) : File :=
  let x := {offer with what := {offer.what with units := n}}
  let t := {onOrder with frame := {onOrder.frame with proposal := x}, allTogether := true, partRules := []}
  {t := t, cut := ⟨5,3⟩,answers := [no]}

def over := sized 101
def plain : Context := ⟨[⟨.term,4⟩],4,true,none,none,none⟩
def portion : Alternative := ⟨over.t.frame.proposal,100,false⟩
def free := {plain with alternative := some portion}
def both := {free with also := some (no,100)}

def snapshot (z : Report) :=
  (z.proposal.what.units,z.excessOffered,z.package,z.canSeparateOrExact,
    z.rejectedDue,z.toAccept,z.inDelay,z.refusalAllowed)

def probe (f : File) (s : Context) (m := Measure.reserve) (a := now) (v := Reading.listed) :=
  (run v m a (some f) s).map snapshot

def demands (a : Ledger) (f : File) (s := plain) :=
  (run .listed .reserve a (some f) s).map (fun z => z.book.demands)

def denied (g : Option Bool) : Option (PersonalOffer.Result × Account) :=
  some (⟨some .decline,g,some (ask 10 100)⟩,⟨0,100,0⟩)

def prior (a : Ledger) (f : File) (m := Measure.reserve) (v := Reading.listed) :=
  (read v m a (some f)).map fun w => (w.learned,w.demands,w.receipt)

theorem witness (v : Reading) :
    Path now (some over) plain over (some no) ∧ Path now (some over) both over (some no) ∧
    Informed now order ∧ Commissioned over.t.frame ∧
    over.t.frame.same = false ∧ over.t.frame.principal.direct over.t.frame.asDebtor = true ∧
    grounds v over.t = [.order] ∧ must v over.t = false ∧
    must v (exactTender over.t) = true ∧
    Entire.read v now (some over) = none ∧
    Entire.read v (book order ⟨5,1⟩) (some over) = none := by
  have h : History now (some over) over (some no) := (scan_iff ..).mp rfl
  refine ⟨⟨h,(located_iff ..).mp rfl,(dated_iff ..).mp rfl⟩,
    ⟨h,(located_iff ..).mp rfl,(dated_iff ..).mp rfl⟩,
    (knowledge ..).mp (show order ∈ [order] from List.mem_cons_self _ _),h.2.1.order,
    rfl,rfl,(mandate h.2.1 v).1,?_,?_,?_,?_⟩ <;> cases v <;> rfl

theorem thresholds (v : Reading) :
    read v .reserve now (some (sized 0)) = none ∧
    prior now (sized 99) .reserve v =
      some ([order],[ask 10 100],denied (some true)) ∧
    prior now (sized 100) .reserve v =
      some ([order],[ask 10 100],denied (some false)) ∧
    prior now over .reserve v = some ([order],[ask 10 100],denied none) ∧
    prior now over .exactOnly v = some ([order],[ask 10 100],denied (some true)) ∧
    prior now (sized 102) .reserve v = prior now over .reserve v ∧
    prior (book order) over .reserve v = some ([order],[ask 10 100],none) ∧
    prior (book order ⟨5,1⟩) over .reserve v =
      some ([order],[ask 10 100],some (⟨none,none,some (ask 10 100)⟩,⟨0,100,0⟩)) ∧
    prior now {over with answers := [reaction .accept]} .reserve v = none ∧
    prior now {(sized 100) with answers := [reaction .accept]} .reserve v =
      some ([order],[],some (⟨some .accept,some true,none⟩,⟨100,0,0⟩)) := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem splitScope (v : Reading) :
    probe (sized 100) plain .reserve now v =
      some (100,0,.required,true,true,100,100,some false) ∧
    probe over plain .reserve now v =
      some (101,1,.unresolved,false,false,0,0,none) ∧
    probe over plain .exactOnly now v =
      some (101,1,.mayRefuse,false,false,0,0,some true) ∧
    probe over free .exactOnly now v =
      some (101,1,.mayRefuse,true,false,100,0,some true) ∧
    probe over free .reserve now v =
      some (101,1,.unresolved,true,false,100,0,none) ∧
    probe over both .exactOnly now v =
      some (101,1,.mayRefuse,true,true,100,100,some false) ∧
    probe over both .reserve now v =
      some (101,1,.unresolved,true,true,100,100,some false) ∧
    probe (sized 102) both .reserve now v =
      some (102,2,.unresolved,false,false,0,0,none) ∧
    probe over both .reserve (book order ⟨5,2⟩) v =
      some (101,1,.unresolved,true,false,100,0,none) ∧
    probe over both .reserve (book order ⟨5,4⟩) v = probe over both .reserve now v := by
  cases v <;> repeat' first | apply And.intro | rfl

theorem objections :
    probe {over with t := {over.t with selectPerson := [.essence]}} both =
      some (101,1,.mayRefuse,true,true,0,0,some true) ∧
    probe {over with t := {over.t with elsewhereDefective := true}} both =
      some (101,1,.mayRefuse,true,true,0,0,some true) ∧
    probe {over with t := {over.t with divisible := false}} both = probe over plain ∧
    probe over {both with alternative := some {portion with tiedToRest := true}} =
      probe over plain ∧
    probe over {both with alternative := some {portion with units := 99}} = probe over plain ∧
    probe over {both with also := some (no,101)} = probe over free ∧
    probe over {both with also := some ({no with uid := 13},100)} = probe over free ∧
    probe over {both with readyWithHelp := false} =
      some (101,1,.unresolved,true,true,100,0,some false) ∧
    probe over {both with cured := some ⟨5,4⟩} = probe over both ∧
    probe over {both with cured := some ⟨5,4⟩} .reserve (book order ⟨5,4⟩) =
      some (101,1,.unresolved,true,true,100,0,some false) ∧
    probe over {both with cured := some ⟨5,2⟩} = none ∧
    probe over {both with place := 6} = none ∧
    probe {over with t := {over.t with due := ⟨5,0⟩}} both = none := by
  repeat' first | apply And.intro | rfl

def replace (x : Item Delivery) :=
  {over with t := {over.t with frame := {over.t.frame with proposal := x}}}
def x := over.t.frame.proposal
def swap (d : Item Order) :=
  {over with t := {over.t with frame := {over.t.frame with directions := [d]}}}
def moved := {direction with what := {direction.what with performer := 31}}
def later := {direction with time := ⟨5,2⟩}
def alien := {direction with deal := 70}
def altered := {no with what := {no.what with toWhom := 31}}
def pending := probe over both .reserve (book order ⟨5,2⟩)

theorem substitution :
    probe (replace {x with deal := 70}) both = none ∧
    probe (replace {x with what := {x.what with object := .money 2}}) both = none ∧
    probe (replace {x with what := {x.what with forKey := 8}}) both = none ∧
    probe (replace {x with what := {x.what with recipient := 21}}) both = none ∧
    probe (replace {x with what := {x.what with giver := 31}}) both = none ∧
    probe over both .reserve {now with third := 31} = none ∧
    probe (swap moved) both .reserve (book (entry moved) ⟨5,3⟩) = none ∧
    probe (swap later) both .reserve (book (entry later) ⟨5,3⟩) = none ∧
    probe (swap alien) both .reserve (book (entry alien) ⟨5,3⟩) = none ∧
    probe {over with answers := [altered]} both = pending ∧
    probe {over with answers := [{no with deal := 70}]} both = pending ∧
    probe {over with answers := [{no with what := {no.what with offer := 9}}]} both = pending ∧
    probe {over with answers := [{no with time := ⟨5,1⟩}]} both = pending ∧
    probe {over with answers := [{no with uid := direction.uid}]} both = none ∧
    probe {over with answers := [{no with uid := 11,time := ⟨5,2⟩},no]} both = none ∧
    probe over {both with alternative := some {portion with source := {x with deal := 70}}} =
      probe over plain := by
  repeat' first | apply And.intro | rfl

def pact31 := {pact41 with what := {pact41.what with
  maker := 31,meeting := ⟨31,20,[],63,[⟨31,63⟩,⟨20,63⟩]⟩}}
def pact42 := {pact41 with what := {pact41.what with units := 42}}
def independentCase (p : Item Pact) := demands (extra now p) (plus over p) both
def at31 := {(book (entry moved) ⟨5,3⟩) with third := 31}
def by31 :=
  let b := swap moved
  let y := {x with what := {x.what with giver := 31}}
  {b with answers := [altered], t := {b.t with frame := {b.t.frame with proposal := y}}}

theorem parties :
    demands now over both = some [ask 10 100] ∧
    demands at31 by31 = some [ask 10 100] ∧
    demands (extra at31 pact31) (plus by31 pact31) = some [ask 10 100,ask 31 41] ∧
    independentCase pact41 = some [ask 10 100,ask 30 41] ∧
    independentCase pact42 = some [ask 10 100,ask 30 42] ∧
    Origin.introduction (action pact31) (promise pact31) = true ∧
    independentCase pact31 = some [ask 10 100] ∧
    independentCase {pact41 with deal := 18} = some [ask 10 100] ∧
    independentCase {pact41 with deal := 7} = some [ask 10 100] ∧
    independentCase {pact41 with time := ⟨5,4⟩} = some [ask 10 100] ∧
    demands now (plus over) = none ∧
    demands (extra now) (plus over pact42) = none ∧
    demands (extra now) (plus over {pact41 with deal := 29}) = none ∧
    prior (book order ⟨5,3⟩ ⟨4,1⟩) over = some ([],[ask 10 100],denied none) := by
  repeat' first | apply And.intro | rfl


open Revision
open PartialDefence.Tests (request start cover payment)

def sums (a : Ledger) (f : File) (s : Context) (xs : List Life.Event) :=
  let w := Money.compare .listed .reserve a (some f) s start (request 40 xs) Integrated.strict
  (w.1.map (fun z => z.answer.principal.book.remaining),
    w.2.map (fun z => (z.book.demands,z.excessOffered,z.inDelay)))

theorem moneyInput :
    sums now over plain [] = (.ok 100,some ([ask 10 100],1,0)) ∧
    sums now over both [] = (.ok 100,some ([ask 10 100],1,100)) ∧
    sums now over both [cover] = sums now over both [] ∧
    sums (extra now) (plus over) both [] = (.ok 100,some ([ask 10 100,ask 30 41],1,100)) ∧
    (sums now over both [payment]).2 = none ∧
    (sums now over both [{payment with fact := .paid 10 20 10 101}]).2 = none ∧
    (sums now over both [{payment with fact := .paid 10 20 10 1}]).2 = none := by
  repeat' first | apply And.intro | rfl



theorem insufficient :
    ¬ ∃ predict : Ledger → Option File → Option Alternative → Nat,
      ∀ a o s z, run .listed .exactOnly a o s = some z →
        predict a o s.alternative = z.inDelay := by
  rintro ⟨predict,rule⟩
  have a : predict now (some over) free.alternative = 0 :=
    rule now (some over) free (report .listed .exactOnly now free over (some no)) rfl
  have b : predict now (some over) free.alternative = 100 :=
    rule now (some over) both (report .listed .exactOnly now both over (some no)) rfl
  exact (by decide : (0 : Nat) ≠ 100) (a.symm.trans b)



theorem twoReadings :
    ∃ z w, run .listed .reserve now (some over) plain = some z ∧
      run .listed .exactOnly now (some over) plain = some w ∧
      z.book.demands = w.book.demands ∧ z.package ≠ w.package ∧
      z.refusalAllowed ≠ w.refusalAllowed := by
  exact ⟨report .listed .reserve now plain over (some no),
    report .listed .exactOnly now plain over (some no),rfl,rfl,rfl,
    by exact (by decide : Verdict.unresolved ≠ .mayRefuse),
    by exact (by decide : (none : Option Bool) ≠ some true)⟩

end Dogma.Foreign.PartialDefence.Before.ExtraOffer.Tests
