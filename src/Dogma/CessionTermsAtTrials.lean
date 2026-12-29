import Dogma.CessionTermsAtExercise
import Dogma.OutsideRole

set_option autoImplicit false
namespace Dogma.Cession.TermsAt.Trials
open Mail
open Mail.Trials (bare inbox letter)
open Cession.Trials (m)



inductive Form where | paper | digital
  deriving Repr, DecidableEq
inductive Limit where
  | channel (form : Form)
  | gate (condition : Bundle.Condition)
  deriving Repr, DecidableEq

def test (k : Form) : Limit → Moment → Bool
  | .channel x, _ => x == k
  | .gate c, t => Bundle.met t c

def pay (n : Nat) (pos := 0) (payee := 3) : Item Delivery :=
  ⟨30,17,⟨5,pos⟩,⟨7,2,payee,.money 1,n⟩⟩

def loan : File :=
  ⟨bare,[pay 40],inbox [letter m 3 8 1],m,true,true,true,⟨20,1⟩,true⟩

def clearRules : Rules := ⟨.no,.no,false⟩
def unknownLaw : Rules := ⟨.unknown,.no,false⟩
def byLaw : Rules := ⟨.yes,.no,false⟩
def byContract : Rules := ⟨.no,.yes,false⟩
def together : Rules := ⟨.yes,.yes,false⟩
def incompatible : Rules := ⟨.yes,.yes,true⟩
def contrary : Rules := ⟨Evidence.yes.meet .no,.no,false⟩

def row (v : Limit) : Clause Limit := ⟨identify bare,3,⟨1,0⟩,none,v⟩

def gate := row (.gate (.delaying (some ⟨16,2⟩)))
def rule (k : Form) := {row (.channel k) with starts := ⟨5,1⟩}
def old := {row (.channel .paper) with stops := some ⟨5,1⟩}
def later := {row (.gate .unconditional) with starts := ⟨5,2⟩}
def other := {row (.channel .paper) with subject := {identify bare with key := 77}}
def outsider := {row (.channel .paper) with holder := 6}

def rows (k : Form) := [old,other,rule k,gate,later,outsider]
def book (k : Form) := contents m.old (rows k)
def report (k : Form) (f := loan) (r := clearRules) := decideAt f (book k) r
def figure (f : File) := (report .digital f).map fun a =>
  (a.date,a.prior.current.b.creditor,a.acquired.current.b.creditor,
    a.acquired.current.b.debtor,a.acquired.current.b.units,a.terms.due)

def demand (who := 6) (n := 60) : Demand := ⟨who,2,.doAct,.money 1,n⟩
def probe (k request : Form) (t := loan.asOf) (x := demand) :=
  (report k).map (exercise (test request) t x)

theorem principal :
    figure loan = some (⟨5,1⟩,3,6,2,60,⟨20,1⟩) ∧
    figure {loan with asOf := ⟨5,1⟩} = figure loan ∧
    figure {loan with asOf := ⟨5,0⟩} = none ∧
    figure {loan with payments := [pay 40 1]} = none ∧
    figure {loan with payments := [pay 40 2]} = some (⟨5,1⟩,3,6,2,100,⟨20,1⟩) ∧
    figure {loan with payments := [pay 99]} = some (⟨5,1⟩,3,6,2,1,⟨20,1⟩) ∧
    figure {loan with payments := [pay 100]} = none ∧
    figure {loan with payments := [pay 40 0 9]} = some (⟨5,1⟩,3,6,2,100,⟨20,1⟩) := by
  repeat' first | apply And.intro | rfl



def shift (i : Nat) := {loan with move := {m with date := ⟨5,i⟩}, box := inbox []}

theorem cutMoves :
    snapshot loan (book .digital) clearRules =
      some (3,6,2,⟨5,1⟩,60,⟨⟨20,1⟩,[.channel .digital,gate.value]⟩) ∧
    snapshot (shift 1) (book .digital) clearRules = snapshot loan (book .digital) clearRules ∧
    snapshot (shift 2) (book .digital) clearRules =
      some (3,6,2,⟨5,2⟩,60,⟨⟨20,1⟩,[.channel .digital,gate.value,later.value]⟩) ∧
    snapshot loan (contents 3 ([] : List (Clause Limit))) clearRules =
      some (3,6,2,⟨5,1⟩,60,⟨⟨20,1⟩,[]⟩) := by
  repeat' first | apply And.intro | rfl

theorem attempts :
    figure {loan with move := {m with key := 77}} = none ∧
    figure {loan with move := {m with next := m.old}} = none ∧
    figure {loan with move := {m with next := m.debtor}} = none ∧
    figure {loan with move := {m with id := 30}} = none ∧
    figure {loan with initial := {bare with char := .maintenance}} = none ∧
    figure {loan with give := false} = none ∧
    figure {loan with accept := false} = none ∧
    figure {loan with permitted := false} = none ∧
    answers {loan with complete := false} (book .digital) clearRules = [.unverified] := by
  repeat' first | apply And.intro | rfl

theorem switches :
    (report .digital).map (·.terms.other) = some [.channel .digital,gate.value] ∧
    (deliver loan (rows .digital)).map (·.holder) = [6,6] ∧
    probe .digital .digital ⟨20,0⟩ = some false ∧
    probe .digital .digital ⟨20,1⟩ = some true ∧
    probe .digital .paper = some false ∧
    probe .paper .paper = some true ∧
    probe .paper .digital = some false ∧
    probe .digital .digital loan.asOf (demand 3) = some false ∧
    probe .digital .digital loan.asOf (demand 6 100) = some false ∧
    (decideAt loan (contents 3 [rule .digital,{gate with value := .gate (.delaying none)}])
      clearRules).map (exercise (test .digital) loan.asOf demand) = some false := by
  repeat' first | apply And.intro | rfl


def reduced (k : Form) := (report k).map (fun a => (a.acquired.current,a.date))

theorem cannotReduce :
    reduced .digital = reduced .paper ∧
    ¬∃ g : Option (Right × Moment) → Option Bool, ∀ k,
      g (reduced k) = probe k .digital := by
  refine ⟨rfl,?_⟩
  rintro ⟨g,u⟩
  have a : g (reduced .digital) = some true := u .digital
  have b : g (reduced .digital) = some false := u .paper
  exact Bool.noConfusion (Option.some.inj (a.symm.trans b))

theorem specialCases :
    clearRules.presumption = .yes ∧ unknownLaw.presumption = .unknown ∧
    unknownLaw.options = [.ordinary,.statute] ∧
    report .digital loan unknownLaw = none ∧
    answers loan (book .digital) byLaw = [.special .statute] ∧
    answers loan (book .digital) byContract = [.special .pact] ∧
    answers loan (book .digital) together = [.special .both] ∧
    answers loan (book .digital) incompatible = [] ∧
    answers loan (book .digital) contrary = [] ∧
    (Rules.mk .no .unknown false).options = [.ordinary,.pact] ∧
    report .digital loan byLaw = none ∧ report .digital loan byContract = none ∧
    report .digital loan incompatible = none ∧ report .digital loan contrary = none := by
  repeat' first | apply And.intro | rfl

def plea : Defence.Plea := ⟨7,2,3,⟨4,1⟩,⟨4,1⟩,⟨9,0⟩,true⟩
def answer (p : Defence.Plea) (v := Defence.Reading.basis) (f := loan) :=
  response f (book .digital) clearRules v p
def arose (i : Nat) := {plea with arisen := ⟨8,i⟩, available := ⟨8,3⟩}

theorem objection :
    answer plea = some true ∧ answer plea .held = some true ∧
    answer (arose 1) = some true ∧ answer (arose 2) = some false ∧
    answer (arose 1) .held = some false ∧
    answer {plea with against := 6} = some false ∧
    answer {plea with proved := false} = some false ∧
    answer {plea with key := 77} = some false ∧
    answer plea .basis {loan with payments := [pay 40 2]} = none ∧
    answer plea .basis {loan with box := inbox [letter m 3 4 0]} = none := by
  repeat' first | apply And.intro | rfl


theorem witness :
    ∃ a, report .digital = some a ∧ Facts loan a.prior ∧
      Mail.review bare loan.box m.date (loan.journal a.prior) = some a.acquired ∧
      a.acquired.current.b.units = 60 ∧
      answers loan (book .digital) unknownLaw = [.ordinary a,.special .statute] ∧
      Silent.assign loan.reference true true [a.prior.current] .together [] =
        some (a.acquired.current,[]) := by
  let a := (report .digital).get (by rfl)
  have ok : decideAt loan (book .digital) clearRules = some a := rfl
  have g := (sameTerms ok).1
  exact ⟨a,ok,((ledger_iff ..).mp g).1,replay g m.date rfl,rfl,rfl,rfl⟩




def wire (p : Item Delivery) : Item Foundations.Remittance :=
  ⟨p.uid,p.what.forKey,p.time,⟨p.what.giver,p.what.recipient,bare.b.debtor,p.what.units⟩⟩

def original :=
  let b := loan.initial.b
  let events := ⟨1,b.key,1,0,.opened⟩ :: loan.payments.map (fun p => Foundations.toLedger (wire p))
  let i : Revision.Input :=
    ⟨⟨⟨⟨b.key,b.creditor,b.debtor,9,4,b.units,true⟩,loan.move.date.day,events⟩,
      some loan.move.date.day,OutsideRole.rules⟩,{},{}⟩
  Revision.Integrated.Tests.recorded i

def earlier (p : Revision.Integrated.Policy) :=
  (Revision.Integrated.evaluate original p).map fun z =>
    (Foundations.money z.history,z.answer.principal.book.remaining)

set_option maxRecDepth 10000 in
theorem samePayment :
    earlier Revision.Integrated.strict = .ok ([wire (pay 40)],60) ∧
    earlier Revision.Integrated.journal = .ok ([wire (pay 40)],60) ∧
    (report .digital).map (·.acquired.current.b.units) =
      some (Dogma.balance bare.b m.date loan.payments).openAmount ∧
    (report .digital).map (·.acquired.current.b.units) = some 60 := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.TermsAt.Trials
