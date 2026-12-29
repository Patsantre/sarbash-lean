import Dogma.PersonalInstructionHistory

set_option autoImplicit false
namespace Dogma.Foreign.PersonalInstruction.Tests
open Actor PersonalOffer


def order := instruction false true
def scene (o : Object) : Frame :=
  { forDebtor o 30 5 100 with directions := [order] }

def base : File :=
  { frame := scene (.service 40), subject := .legalAct 40 10 20 20, trust := .yes,
    due := ⟨6, 0⟩, cut := ⟨5, 2⟩ }
def paper : Grant := ⟨base.debt, 20, 30, ⟨4, 2⟩, ⟨4, 3⟩⟩
def impediment : Obstacle := ⟨base.debt, 10, 20, ⟨4, 1⟩, ⟨6, 1⟩⟩
def allowed : File := {base with grants := [paper]}
def urgent : File := {base with obstacles := [impediment]}
def before : Moment := ⟨4, 1⟩

def replyTo (f : File) (c : Choice) := PersonalOffer.Tests.reply (tender f) c
def refused (f : File) : File := {f with replies := [replyTo f .decline]}
def received (f : File) : File := {f with replies := [replyTo f .accept]}

def silent (f : File) : Option Result := some ⟨none, none, some f.debt.answer⟩
def lawful (f : File) : Option Result := some ⟨some .decline, some true, some f.debt.answer⟩
def wrongful (f : File) : Option Result := some ⟨some .decline, some false, some f.debt.answer⟩
def paid : Option Result := some ⟨some .accept, some true, none⟩

theorem witnesses :
    Ready base ∧ Mandate base ∧ Commissioned base.frame ∧
    Ready allowed ∧ Transfer allowed ∧ Ready urgent ∧ Transfer urgent := by
  obtain ⟨r, o, m, _⟩ := (illustration_iff base 40).mp rfl
  exact ⟨r, m, o, r, (transfer_iff allowed r m).mp ((entrusted_iff ..).mp rfl),
    r, (transfer_iff urgent r m).mp ((entrusted_iff ..).mp rfl)⟩

theorem ordinary :
    select base before = [.essence] ∧ select base order.time = [.essence] ∧
    (tender base).selectPerson = [.essence] ∧
    must .listed (tender base) = false ∧ options .listed (tender base) = [.accept, .decline] ∧
    exposed .listed (tender base) = [10, 30] ∧ read base = silent base ∧
    read (refused base) = lawful base ∧ outstanding (refused base) = some true ∧
    read (received base) = paid ∧ outstanding (received base) = some false ∧
    (tender (received base)).selectPerson = [.essence] := by
  repeat' first | apply And.intro | rfl

theorem consentChange :
    select allowed before = [.essence] ∧ select allowed order.time = [] ∧
    empowered allowed order.time = true ∧ empowered allowed allowed.offered = false ∧
    (tender allowed).selectPerson = [] ∧ must .listed (tender allowed) = true ∧
    options .listed (tender allowed) = [.accept] ∧ exposed .listed (tender allowed) = [] ∧
    read allowed = silent allowed ∧ read (refused allowed) = wrongful allowed ∧
    outstanding (refused allowed) = some false ∧ read (received allowed) = paid := by
  repeat' first | apply And.intro | rfl

def late : File := {base with grants := [{paper with start := ⟨4, 3⟩, untilTime := ⟨6, 0⟩}]}
def earlyEnd : File := {base with grants := [{paper with start := before, untilTime := order.time}]}
def unassigned : File :=
  {allowed with frame := {base.frame with directions := []}}
def wrongTask : Bond := {base.debt with source := 90}

theorem grantLimits :
    empowered late late.offered = true ∧ read (refused late) = lawful late ∧
    entrusted earlyEnd earlyEnd.offered = false ∧
    empowered unassigned order.time = true ∧
    (tender unassigned).selectPerson = [.essence] ∧
    read (refused unassigned) = lawful unassigned ∧
    entrusted {base with grants := [{paper with nominee := 31}]} base.offered = false ∧
    entrusted {base with grants := [{paper with issuer := 10}]} base.offered = false ∧
    entrusted {base with grants := [{paper with debt := wrongTask}]} base.offered = false ∧
    entrusted {allowed with frame := {base.frame with directions := [instruction false false]}}
      base.offered = false := by
  repeat' first | apply And.intro | rfl

def byDeadline : File := {base with obstacles := [{impediment with ableAgain := base.due}]}
theorem urgencyChange :
    select urgent before = [.essence] ∧ select urgent order.time = [] ∧
    (tender urgent).selectPerson = [] ∧ must .listed (tender urgent) = true ∧
    read (refused urgent) = wrongful urgent ∧ read (received urgent) = paid ∧
    (tender byDeadline).selectPerson = [.essence] ∧ read (refused byDeadline) = lawful byDeadline ∧
    entrusted {urgent with due := ⟨5, 0⟩} base.offered = false ∧
    entrusted {base with obstacles := [{impediment with since := ⟨4, 3⟩}]} base.offered = false ∧
    entrusted {base with obstacles := [{impediment with interestOf := 30}]} base.offered = false ∧
    entrusted {base with obstacles := [{impediment with unable := 20}]} base.offered = false ∧
    entrusted {base with obstacles := [{impediment with debt := wrongTask}]} base.offered = false := by
  repeat' first | apply And.intro | rfl

def cash : File := {base with subject := .ordinary, frame := scene (.money 1)}
def untasked : File := {cash with frame := {cash.frame with directions := []}}
def overdue : File := {untasked with due := ⟨5, 0⟩}
def generic : File := {base with subject := .ordinary}
def book : File := {generic with frame := scene (.work 40)}
def author : File := {book with subject := .workBy 40 10}
def clause (b : Bond) (a : Authority) : Clause := ⟨b, a, .perform, 10⟩

theorem qualification :
    illustration base 40 = true ∧ illustration base 41 = false ∧
    illustration {base with trust := .unknown} 40 = false ∧
    illustration {base with trust := .no} 40 = false ∧
    illustration allowed 40 = false ∧ illustration urgent 40 = false ∧
    (tender {base with trust := .no}).selectPerson = [.essence] ∧
    mandate {base with subject := .legalAct 40 30 20 20} = false ∧
    mandate {base with subject := .legalAct 41 10 20 20} = false ∧
    mandate {base with subject := .legalAct 40 10 10 20} = false ∧
    mandate {base with subject := .legalAct 40 10 20 10} = false ∧
    mandate {base with frame := {base.frame with principal := {base.debt with basis := .injury}}} = false ∧
    mandate {cash with subject := base.subject} = false ∧
    (tender generic).selectPerson = [] ∧ (tender book).selectPerson = [] ∧
    (tender author).selectPerson = [.essence] ∧
    (tender {book with subject := .workBy 40 31}).selectPerson = [] := by
  repeat' first | apply And.intro | rfl

def strict : File := {allowed with clauses := [clause base.debt .agreement]}
def multiple : File :=
  {base with clauses := [clause base.debt .act, clause base.debt .statute,
    clause base.debt .agreement, clause base.debt .act]}

theorem independentGrounds :
    (tender multiple).selectPerson = [.law, .regulation, .contract, .essence] ∧
    entrusted strict strict.offered = true ∧ (tender strict).selectPerson = [.contract] ∧
    read (refused strict) = lawful strict ∧ read (received strict) = paid ∧
    (tender {generic with clauses := [clause base.debt .act]}).selectPerson = [.regulation] ∧
    (tender {generic with clauses := [clause wrongTask .act]}).selectPerson = [] ∧
    (tender {generic with clauses := [⟨base.debt, .act, .receive, 10⟩]}).selectPerson = [] ∧
    (tender {generic with clauses := [⟨base.debt, .act, .perform, 31⟩]}).selectPerson = [] := by
  repeat' first | apply And.intro | rfl

def risk : Threat :=
  ⟨30, 10, 7, 8, 8, true, true, untasked.debt, untasked.frame.proposal⟩
def endangered : File := {untasked with threats := [risk]}
def statutory (f : File) : File := {f with clauses := [clause f.debt .statute]}

theorem payments :
    cash.trust = base.trust ∧ (tender cash).selectPerson = [] ∧
    grounds .listed (tender cash) = [.order] ∧ must .listed (tender cash) = true ∧
    read (refused cash) = wrongful cash ∧ read (received cash) = paid ∧
    must .listed (tender untasked) = false ∧ options .listed (tender untasked) = [] ∧
    read (refused untasked) = none ∧ read (received untasked) = none ∧
    grounds .listed (tender overdue) = [.overdue] ∧ read (refused overdue) = wrongful overdue ∧
    read (refused {overdue with excuseDelay := true}) = none ∧
    grounds .listed (tender endangered) = [.loss] ∧ read (refused endangered) = wrongful endangered ∧
    read (refused {endangered with threats := [{risk with holder := 31}]}) = none ∧
    read (refused (statutory cash)) = lawful cash ∧
    read (refused (statutory overdue)) = lawful overdue ∧
    read (refused (statutory endangered)) = lawful endangered ∧
    read (received (statutory endangered)) = paid := by
  repeat' first | apply And.intro | rfl

def yes := replyTo base .accept
def no := replyTo base .decline
def later := {yes with uid := 13, time := ⟨5, 3⟩}
def collision (n : Key) : File :=
  { base with
    cut := ⟨5, 3⟩, replies := [later]
    frame := {base.frame with directions := [order, {order with uid := n, deal := 99, time := ⟨5, 2⟩}]} }

theorem log :
    read {base with replies := [yes], cut := base.offered} = silent base ∧
    read {base with replies := [yes], cut := before} = none ∧
    read {base with replies := [{yes with time := base.offered}]} = silent base ∧
    read {base with replies := [{yes with what := {yes.what with byWhom := 31}}]} = silent base ∧
    read {base with replies := [{yes with what := {yes.what with toWhom := 10}}]} = silent base ∧
    read {base with replies := [{yes with what := {yes.what with debt := wrongTask}}]} = silent base ∧
    read {base with replies := [{yes with what := {yes.what with offer := 99}}]} = silent base ∧
    read {base with replies := [no, later]} = lawful base ∧
    read {base with replies := [no, later], cut := ⟨5, 3⟩} = none ∧
    read (collision 13) = none ∧ read (collision 14) = paid ∧
    read {base with frame := {base.frame with jobs := [staff]}} = none ∧
    read {base with frame := {base.frame with directions := [{order with time := base.offered}]}} = none ∧
    read {base with frame := forDebtor (.service 40) 30 5 99} = none ∧
    read {base with frame := forDebtor (.service 40) 10 5 100} = none := by
  repeat' first | apply And.intro | rfl

theorem disputed :
    (histories (refused base) paper .unknown).map assess =
      [some ⟨false, true, ⟨some .decline, some true, some base.debt.answer⟩, true⟩,
       some ⟨true, false, ⟨some .decline, some false, some base.debt.answer⟩, false⟩] ∧
    (histories (received base) paper .unknown).map assess =
      [some ⟨false, true, ⟨some .accept, some true, none⟩, false⟩,
       some ⟨true, false, ⟨some .accept, some true, none⟩, false⟩] ∧
    assess (received urgent) = assess (received allowed) ∧
    assess (refused byDeadline) = assess (refused base) ∧
    assess (refused cash) = some ⟨true, false, ⟨some .decline, some false, some cash.debt.answer⟩, false⟩ ∧
    assess (collision 13) = none ∧
    (histories (refused base) paper .no).map read = [lawful base] ∧
    (histories (refused base) paper .yes).map read = [wrongful base] ∧
    histories base paper .conflict = [] := by
  repeat' first | apply And.intro | rfl


theorem refutation :
    (¬ ∀ f : File, Ready f → f.trust = .yes → Personal f f.offered) ∧
    (¬ ∀ f : File, Ready f → Mandate f → Transfer f → must .listed (tender f) = true) ∧
    (¬ ∀ f : File, read f = paid → Choice.decline ∉ options .listed (tender f)) := by
  have readyCash : Ready cash := ((read_iff (refused cash) _).mp
    (show read (refused cash) = wrongful cash from rfl)).1
  refine ⟨fun h => (clear_iff cash _).mp rfl (h cash readyCash rfl), ?_, ?_⟩
  · intro h
    have wrong := h strict witnesses.1 witnesses.2.1 witnesses.2.2.2.2.1
    exact (show must .listed (tender strict) ≠ true by decide) wrong
  · intro h
    exact h (received base) rfl (by decide)

end Dogma.Foreign.PersonalInstruction.Tests
