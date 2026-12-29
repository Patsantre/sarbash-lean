import Dogma.SeparateTests
import Dogma.RefundDoubtChoice
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

namespace Dogma.RefundDoubt
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)

namespace Trials
open SecondLook.Trials (build pay demand debit askQ packet msg)


def transfer (late : Bool) (n : Nat) := {pay 15 1 2 n with order := if late then 25 else 15}

def base (ground : Option Bool) (es : List Life.Event := [])
    (marks : List Model.Recourse := []) (docs : List Document := [])
    (target : Option Bool := some true) (told : Option Bool := some false) :=
  build ([pay 10 2 1 86,pay 20 4 1 80] ++ es) marks docs [] target ground 80 told

def gap (late : Bool) (n := 6) (known := Dogma.Evidence.yes) : Gap :=
  ⟨if late then 4 else 3,transfer late n,known⟩

def file (ground : Option Bool) (late := false) (n := 6)
    (es : List Life.Event := []) (marks : List Model.Recourse := [])
    (docs : List Document := []) (target : Option Bool := some true) :=
  insert (base ground es marks docs target) askQ (gap late n)

def showAt (i : Request) (q := askQ) (s := packet []) (v := Bases.Reading.separate) :=
  (statements v i s q).map fun y =>
    (y.transferred,y.reservedLeft,y.inclusion,y.common,y.expenses.map fun a =>
      (a.source,a.face,a.paid,a.left,a.row.detail.selected,a.row.detail.received.fromCreditor,
        a.row.detail.received.fromDebtor,a.row.papers.map Integrated.Entry.document))

def direct (g : Option Bool) (late := false) (n := 80) :=
  file g late 6 [pay 40 1 4 n] [debit 40 20 .refund]

def regress (g : Option Bool) (late := false) (n := 49) :=
  file g late 6 [pay 40 2 4 31,pay 50 2 4 n] [debit 40,debit 50] [demand 80]

def old (i : Request) :=
  (Separate.report .separate i (packet []) askQ).map fun a => a.2.map fun y => y.result.1

def open80 : Position := ⟨20,80,none,0,80,true,true⟩
def known (i : Request) (a := open80) (q := askQ) :=
  settledAt .separate i (packet []) q none a

def statusAt (i : Request) := (inspect .separate i (packet []) askQ).sheet.map Frame.stamp

def journal (i : Request) (g : Option Gap := none) (q := askQ) :=
  (RefundDoubt.review .separate i (packet []) q g).map fun r =>
    (r.original.input.story.raw.events.map Life.Event.id, r.cases.map fun c =>
      (c.inclusion q,Separate.cash r.original q.discharge .refund,
        Separate.remainder r.original c.sheet.book q.discharge,(c.finding (packet []) q).common))

def pending (late : Bool) (n := 6) := some (gap late n .unknown)
def reg31 (g : Option Bool) (late := false) :=
  file g late 6 [pay 40 2 4 31] [debit 40] [demand 80]
def filed (g : Option Bool) (late := false) (docs := [demand 80]) :=
  file g late 6 [] [] docs

def multiple (same : Bool) :=
  let i := build [pay 10 2 1 86,pay 20 4 1 31,pay 25 4 1 49,pay 40 2 4 31,
    pay 50 (if same then 2 else 1) 4 49]
    [debit 40,debit 50 25 (if same then .repeatRegress else .refund)]
    (if same then [demand 31,demand 49 25 32] else [demand 31]) (principal:=80)
  insert (Separate.Trials.modifyOwn none i) askQ (gap false)
def many (u := Pair.Unit.together) := askQ (unit:=u) (ids:=[20,25])

def unlinked (j n : Nat) (g : Option Bool := none) :=
  build [pay 10 2 1 86,pay 20 4 1 80,transfer true n] [debit 15 j .refund] [] []
    (some true) g 80
def double (n : Nat) :=
  file none false 6 [pay 50 1 2 n] [debit 50 10 .refund]
def twoParts (n : Nat) :=
  file none false 4 [pay 50 1 2 n] [debit 50 10 .refund]
def excessAfter := file none false 6 [pay 25 4 1 1]
def onTime :=
  insert (base none (told:=none)) askQ (gap false)
def early := packet [msg 11 12 .yes]
def filing31 := [demand 31,demand 49 20 32]
def splitCost (n : Nat) := file none true 6 [pay 40 1 4 31,pay 50 2 4 n]
  [debit 40 20 .refund,debit 50]


theorem original (g : Option Bool) :
    file g = build [pay 10 2 1 86,pay 15 1 2 6,pay 20 4 1 80]
      [debit 15 10 .refund] [] [] (some true) g 80 := rfl

def both := [Path.refund,Path.repeatRegress]
def answer (a : Inclusion) := [(6,0,a,both,[(20,80,0,80,(none : Option Path),0,0,
  ([] : List Document))])]

theorem strictResults (late : Bool) :
    old (file (some true) late) = some [both] ∧
    old (file none late) = some [] ∧ old (file (some false) late) = some [] ∧
    (inspect .separate (file none late) (packet []) askQ).strictResult =
      .error (.history (.primary (.recovery 15 (.condition .unknown)))) ∧
    (inspect .separate (file (some false) late) (packet []) askQ).strictResult =
      .error (.history (.primary (.recovery 15 (.condition .excluded)))) ∧
    statusAt (file (some true) late) = some .certified ∧
    showAt (file (some true) late) = answer .authorized ∧
    showAt (file none late) = answer .unresolved ∧
    showAt (file (some false) late) = answer .denied := by
  cases late <;> repeat' first | apply And.intro | rfl

theorem movements :
    journal (base (some true)) (pending false) =
      [([1,2,10,20],[(.absent,0,6,both)]),([1,2,10,15,20],[(.authorized,6,0,both)])] ∧
    journal (file none true) =
      [([1,2,10,20,15],[(.unresolved,6,0,both)]),
       ([1,2,10,20,15],[(.denied,6,0,both)]),
       ([1,2,10,20,15],[(.authorized,6,0,both)])] ∧
    journal (file (some false) true) = [([1,2,10,20,15],[(.denied,6,0,both)])] ∧
    journal (base (some false)) (pending true) =
      [([1,2,10,20],[(.absent,0,6,both)]),([1,2,10,20,15],[(.denied,6,0,both)])] := by
  repeat' first | apply And.intro | rfl



theorem before (late : Bool) :
    Independent .separate (base none) (packet []) askQ (pending late) open80 ∧
    Independent .shared (file none late) (packet []) askQ none open80 ∧
    Independent .separate (file (some false) late) (packet []) askQ none open80 := by
  rw [←independent_iff,←independent_iff,←independent_iff]
  cases late <;> repeat' first | apply And.intro | rfl

def fromK (n : Nat) : Position := ⟨20,80,some .refund,n,80-n,true,false⟩
def fromD (n : Nat) : Position := ⟨20,80,some .repeatRegress,n,80-n,false,true⟩

theorem after (late : Bool) :
    known (direct none late 31) (fromK 31) = true ∧
    known (direct none late) (fromK 80) = true ∧
    known (reg31 none late) (fromD 31) = true ∧
    known (regress none late) (fromD 80) = true ∧
    known (regress none late) = false ∧
    known (direct (some false) late) (fromK 80) = true ∧
    known (regress (some false) late) (fromD 80) = true := by
  cases late <;> repeat' first | apply And.intro | rfl

theorem binding :
    showAt (direct none true 31) =
      [(6,0,.unresolved,[.refund],[(20,80,31,49,some .refund,31,0,[])])] ∧
    showAt (reg31 none) =
      [(6,0,.unresolved,[.repeatRegress],[(20,80,31,49,some .repeatRegress,0,31,[demand 80])])] ∧
    showAt (regress (some false) true) =
      [(6,0,.denied,[.repeatRegress],[(20,80,80,0,some .repeatRegress,0,80,[demand 80])])] ∧
    known (filed none) (fromD 0) = true ∧
    known (filed none) open80 (askQ (el:=.paymentsOnly)) = true ∧
    showAt (filed none true filing31) =
      [(6,0,.unresolved,both,[(20,80,0,80,none,0,0,filing31)])] ∧
    showAt (filed none false [demand 81]) = [] ∧
    showAt (filed none false [demand 80 10]) = [] ∧
    showAt (file none false 6 [pay 40 1 4 80] [debit 40 20 .refund] [demand 80]) = [] := by
  repeat' first | apply And.intro | rfl

theorem boundary (late : Bool) :
    Integrated.evaluate (file (some true) late 7) strict =
      .error (.history (.primary (.recovery 15 (.aboveLimit 6)))) ∧
    Integrated.evaluate (file none late 7) strict =
      .error (.history (.primary (.recovery 15 (.condition .unknown)))) ∧
    Integrated.evaluate (file (some false) late 7) strict =
      .error (.history (.primary (.recovery 15 (.condition .excluded)))) ∧
    showAt (file none late 7) = [] ∧ showAt (file (some true) late 7) = [] ∧
    showAt (file (some false) late 7) = [] ∧
    settledAt .separate (base none) (packet []) askQ (pending late 7) open80 = false := by
  cases late <;> repeat' first | apply And.intro | rfl


theorem challenge :
    journal (base (some true)) (pending false 7) =
      [([1,2,10,20],[(.absent,0,6,both)]),([1,2,10,15,20],[])] ∧
    settledAt .separate (base none) (packet []) askQ (some (gap true 7 .no)) open80 = true ∧
    settledAt .separate (base none) (packet []) askQ (some (gap true 6 .conflict)) open80 = false ∧
    settledAt .separate (file none) (packet []) askQ (pending false) open80 = false ∧
    showAt (twoParts 2) = answer .unresolved ∧ showAt (twoParts 3) = [] ∧
    showAt (double 1) = [] ∧ showAt (unlinked 20 6) = [] ∧ showAt (splitCost 49) = [] ∧
    showAt excessAfter = [] ∧ showAt (regress none true 50) = [] ∧
    showAt (direct none true 81) = [] ∧ showAt (file none false 0) = [] ∧
    known (file none true 6 [] [] [] none) = false ∧
    showAt (file none false 6 [pay 40 1 4 31] [debit 40 20 .refund] [] none) = [] ∧
    showAt onTime (s:=early) = [(6,0,.unresolved,[],[(20,80,0,80,none,0,0,[])])] := by
  repeat' first | apply And.intro | rfl

theorem differentGround :
    showAt (file none true 6 [] [] [] (some false)) =
      [(6,0,.unresolved,[.repeatRegress],[(20,80,0,80,none,0,0,[])])] ∧
    showAt (file none true 6 [] [] [] (some false)) (v:=.shared) =
      [(6,0,.unresolved,[],[(20,80,0,80,none,0,0,[])])] := by
  constructor <;> rfl

theorem onePlan :
    showAt (multiple true) many = [(6,0,.unresolved,[.repeatRegress],
      [(20,31,31,0,some .repeatRegress,0,31,[demand 31]),
       (25,49,49,0,some .repeatRegress,0,49,[demand 49 25 32])])] ∧
    showAt (multiple false) (many .each) = [(6,0,.unresolved,[],
      [(20,31,31,0,some .repeatRegress,0,31,[demand 31]),
       (25,49,49,0,some .refund,49,0,[])])] ∧
    showAt (multiple false) many = [] := by
  repeat' first | apply And.intro | rfl

def afterChoice (n : Nat) :=
  insert (base none [pay 40 2 4 31,pay 50 2 4 49] [debit 40,debit 50] [demand 80]) askQ
    ⟨6,{transfer true n with order := 55},.yes⟩

def check20 (i : Request) (g : Option Gap := none) :=
  calculate .separate i (packet []) askQ g 20

theorem calculated :
    check20 (base none) (pending true) = some open80 ∧
    check20 (file (some false)) = some open80 ∧
    check20 (direct none) = some (fromK 80) ∧
    check20 (base none [pay 40 2 4 31] [debit 40] [demand 80]) (pending false) =
      some (fromD 31) ∧
    check20 (afterChoice 6) = some (fromD 80) ∧
    showAt (afterChoice 7) = [] := by
  refine ⟨(calculate_iff ..).mpr ⟨rfl,(before true).1⟩,
    (calculate_iff ..).mpr ⟨rfl,(before false).2.2⟩,
    (calculate_iff ..).mpr ⟨rfl,(independent_iff ..).mp (after false).2.1⟩,
    (calculate_iff ..).mpr ⟨rfl,(independent_iff ..).mp ?_⟩,
    (calculate_iff ..).mpr ⟨rfl,(independent_iff ..).mp ?_⟩,?_⟩ <;> rfl


theorem witness :
    let i := regress none true
    ∃ c π pick, Fits .separate i (packet []) askQ c ∧
      PlanCheck.Compatible c.sheet.book.answer π ∧
      PlanCheck.Across i.input c.sheet.book.answer π ∧
      Integrated.Supports c.sheet.book.answer pick ∧
      c.sheet.book.documents.map Integrated.Entry.document = [demand 80] ∧
      c.sheet.book.answer.receipts = [debit 15 10 .refund,debit 40,debit 50] ∧
      ∃ x ∈ c.costs, Matches .separate (packet []) askQ c x (fromD 80) := by
  intro i
  have t : Independent .separate i (packet []) askQ none (fromD 80) :=
    (independent_iff ..).mp (after true).2.2.2.1
  have mem : i ∈ branches i askQ none := retained i askQ none i (.head _)
  obtain ⟨⟨c,h⟩,every⟩ := t.2 i mem
  obtain ⟨π,pick,a,b,d,_⟩ := h.accounts
  exact ⟨c,π,pick,h,a,b,d,h.facts.2.2,h.facts.2.1,every c h⟩

end Trials
end Dogma.RefundDoubt
