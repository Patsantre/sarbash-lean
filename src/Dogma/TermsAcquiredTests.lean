import Dogma.TermsAcquiredExercise

set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Tests
open TermsAt (Clause Rules Route identify)

def due : Moment := ⟨8,1⟩
def later : Moment := ⟨8,2⟩
def move : Move := ⟨19,17,7,2,3,6,⟨5,1⟩⟩
def initial : Right := ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,100⟩,
  .ordinary,⟨due,none,none⟩⟩
def payment : Item Delivery := ⟨31,17,⟨4,0⟩,⟨7,2,3,.money 1,30⟩⟩
def file (g : Title) : Case :=
  ⟨initial,[payment],⟨.writing,[],[]⟩,move,g,true,later,true⟩
def deed := file (.assignment true true)
def refusal := file (.assignment false true)
def estate := file (.inheritance 3 6 true)
def court := file (.decree true true 6 7)

def common : Rules := ⟨.no,.no,false⟩
def law : Rules := ⟨.yes,.no,false⟩
def pact : Rules := ⟨.no,.yes,false⟩
def openLaw : Rules := ⟨.unknown,.no,false⟩
def demand : Demand := ⟨6,2,.doAct,.money 1,70⟩
def site (p k : Nat) (_t : Moment) := p == k
def clause (n : Nat) (start : Moment) (stop : Option Moment) : Clause Nat :=
  ⟨⟨17,7,2,21⟩,3,start,stop,n⟩



def switchAt (d : Moment) : Sheet Nat :=
  [clause 41 ⟨3,0⟩ (some move.date),clause 42 d none]
def rows := switchAt move.date
def delayed := switchAt ⟨5,2⟩
def continuing (u : Moment) := [clause 41 ⟨3,0⟩ (some u)]
def prior : Mail.State :=
  {first := 3, current := {initial with b := {initial.b with units := 70}}, toHolder := 30}
def acquired : Mail.State :=
  {first := 3, current := {initial with b := {initial.b with units := 70,creditor := 6}},
   history := [move], toHolder := 30}
def expected (ys : Roll Nat) : Result Nat := ⟨prior,acquired,⟨5,1⟩,⟨due,ys⟩⟩
def ask (f : Case) (xs : Sheet Nat) (p : Nat) (t := due) (d := demand) :=
  inspect f xs common none (site p) t d

theorem realPassages :
    Facts estate prior ∧ Received initial.b move.date estate.payments 30 ∧
    (estate.entry prior).what = .pass move (.inheritance 6 true) true ∧
    (court.entry prior).what = .pass move (.court true true 6 7) true ∧
    (deed.entry prior).what = .pass move (.agreement ⟨3,6,true,true,70⟩) true ∧
    Mail.review initial estate.box move.date (estate.journal prior) = some acquired ∧
    Mail.review initial court.box move.date (court.journal prior) = some acquired ∧
    Mail.review initial deed.box move.date (deed.journal prior) = some acquired := by
  have h : ledger estate = some (prior,acquired) := rfl
  exact ⟨((ledger_iff ..).mp h).1,(received_iff ..).mp rfl,rfl,rfl,rfl,replay h,
    replay (f := court) (s := prior) rfl,replay (f := deed) (s := prior) rfl⟩

theorem grounds :
    choose deed rows common none = some (.ordinary,expected [⟨42,none⟩]) ∧
    choose estate rows common none = choose deed rows common none ∧
    choose court rows common none = choose deed rows common none ∧
    snapshot estate rows common none = some (.ordinary,3,6,2,⟨5,1⟩,70,⟨due,[⟨42,none⟩]⟩) ∧
    ledger refusal = none ∧ ledger (file (.assignment true false)) = none ∧
    ledger (file (.inheritance 3 6 false)) = none ∧
    ledger (file (.inheritance 4 6 true)) = none ∧
    ledger (file (.inheritance 3 9 true)) = none ∧
    ledger (file (.decree false true 6 7)) = none ∧
    ledger (file (.decree true false 6 7)) = none ∧
    ledger (file (.decree true true 6 8)) = none ∧
    ledger (file (.decree true true 9 7)) = none := by
  repeat' first | apply And.intro | rfl

theorem exactEstate (a : Result Nat) :
    Text estate rows none .ordinary a ↔ a = expected [⟨42,none⟩] := by
  rw [← onRoute_iff]
  have ok : onRoute estate rows none .ordinary = some (expected [⟨42,none⟩]) := rfl
  rw [ok,Option.some.injEq,eq_comm]

theorem boundary :
    deliver estate rows none = [⟨⟨17,7,2,21⟩,6,⟨5,1⟩,none,42⟩] ∧
    choose estate delayed common none = some (.ordinary,expected []) ∧
    ask estate rows 42 = some true ∧ ask estate rows 41 = some false ∧
    ask estate delayed 41 = some true ∧ ask court rows 41 = some false ∧
    ask deed rows 42 = some true ∧ ask estate rows 42 ⟨8,0⟩ = some false ∧
    ask estate (continuing due) 42 = some true ∧
    ask estate (continuing later) 42 = some false ∧
    ask estate (continuing later) 42 later = some true ∧
    ask estate rows 42 due {demand with byWhom := 3} = some false ∧
    ask estate rows 42 due {demand with quantity := 100} = some false ∧
    ask estate rows 42 due {demand with against := 5} = some false := by
  repeat' first | apply And.intro | rfl




def edit (f : Case) (v : Route) : Edit Nat :=
  ⟨v,⟨17,7,2,21⟩,move,f.title,41,42⟩
def order := edit estate .statute
def amend (r : Rules) (e : Edit Nat) := choose estate (continuing later) r (some e)

theorem changes :
    amend common order = some (.ordinary,expected [⟨41,some later⟩]) ∧
    amend law order = some (.statute,expected [⟨42,some later⟩]) ∧
    inspect estate (continuing later) law (some order) (site 42) due demand = some true ∧
    inspect estate (continuing later) law (some order) (site 41) due demand = some false ∧
    inspect estate (continuing later) law (some order) (site 41) later demand = some true ∧
    choose deed (continuing later) pact (some (edit deed .pact)) =
      some (.pact,expected [⟨42,some later⟩]) ∧
    choose court (continuing later) law (some (edit court .statute)) =
      some (.statute,expected [⟨42,some later⟩]) ∧
    choose estate (continuing later ++ [clause 43 ⟨4,1⟩ none] ++ continuing due) law (some order) =
      some (.statute,expected [⟨42,some later⟩,⟨43,none⟩,⟨42,some due⟩]) ∧
    (∃ a, (.statute,some a) ∈ answers estate (continuing later) law (some order) ∧
      a.terms.other ≠ former estate (continuing later)) := by
  repeat' first | apply And.intro | rfl
  exact (changed_iff ..).mpr ⟨⟨rfl,rfl⟩,⟨prior,realPassages.1⟩,order,rfl,
    by decide,rfl,rfl,rfl,rfl,by decide,_,List.mem_cons_self ..,⟨rfl,rfl,rfl,
      by intro u eq; cases eq; rfl⟩,rfl⟩

theorem branches :
    answers estate (continuing later) openLaw (some order) =
      [(.ordinary,some (expected [⟨41,some later⟩])),(.statute,some (expected [⟨42,some later⟩]))] ∧
    amend openLaw order = none ∧
    answers estate rows law none = [(.statute,none)] ∧
    answers estate rows ⟨.yes,.yes,true⟩ (some order) = [] ∧
    amend ⟨.yes,.unknown,true⟩ order = some (.statute,expected [⟨42,some later⟩]) ∧
    amend ⟨.unknown,.yes,true⟩ (edit estate .pact) = some (.pact,expected [⟨42,some later⟩]) ∧
    amend ⟨.yes,.yes,false⟩ (edit estate .both) = some (.both,expected [⟨42,some later⟩]) ∧
    amend pact order = none ∧ amend law (edit deed .statute) = none ∧
    amend law {order with transfer := {move with date := ⟨5,2⟩}} = none ∧
    amend law {order with subject := {order.subject with source := 99}} = none ∧
    amend law {order with was := 43} = none ∧ amend law {order with now := 41} = none ∧
    choose estate rows law (some order) = none := by
  repeat' first | apply And.intro | rfl

def paidAt (d : Moment) (n : Nat) :=
  {estate with payments := [{payment with time := d, what := {payment.what with units := n}}]}
def units (f : Case) := (choose f rows common none).map fun pair => pair.2.acquired.current.b.units

theorem reject :
    units (paidAt ⟨5,0⟩ 30) = some 70 ∧ units (paidAt ⟨5,1⟩ 30) = none ∧
    units (paidAt ⟨5,2⟩ 30) = some 100 ∧ units (paidAt ⟨5,0⟩ 100) = none ∧
    units (paidAt ⟨5,0⟩ 99) = some 1 ∧
    units {estate with initial := {initial with char := .maintenance}} = none ∧
    units {estate with complete := false} = none ∧ units {estate with permitted := false} = none ∧
    units {estate with asOf := ⟨5,0⟩} = none ∧
    units {estate with payments := [payment,{payment with time := ⟨4,1⟩}]} = none ∧
    ask estate rows 42 ⟨8,3⟩ = none ∧
    choose estate [{clause 41 ⟨1,0⟩ none with holder := 6},
      {clause 41 ⟨1,0⟩ none with subject := {identify initial with key := 8}}] common none =
        some (.ordinary,expected []) := by
  repeat' first | apply And.intro | rfl

def finalCash : Item Delivery := ⟨32,17,⟨8,0⟩,⟨7,2,6,.money 1,70⟩⟩
def further := {estate with payments := [payment,finalCash]}



theorem stale :
    units further = some 70 ∧
    (Mail.review initial further.box due (further.journal prior ++
      [⟨32,17,⟨8,0⟩,.pay finalCash.what⟩])).map (·.current.b.units) = some 0 ∧
    (choose further rows common none).map
      (fun a => TermsAt.exercise (TermsAt.Stop.tryAt (site 42)) due demand a.2) = some true ∧
    ask further rows 42 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TermsAcquired.Tests
