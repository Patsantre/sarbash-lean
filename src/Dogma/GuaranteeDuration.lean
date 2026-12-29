import Dogma.GuaranteeIntake
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Intake.Duration
open Obligations.IndependentGuarantee



inductive Reply where
  | reversed | incompleteEvent | measured (result : Result)
  deriving Repr, DecidableEq

def backwards (doc : Document Key Person) :=
  match doc.issueDate, doc.validity with
  | some a, some ⟨_,.dated last⟩ => decide (last < a)
  | _,_ => false

def openFact (doc : Document Key Person) (c : Case Key Person) (d : Moment)
    (complete : Key → Nat → Bool) :=
  match doc.validity with
  | some ⟨.event i,_⟩ => ((c.event i).dateAsOf d.day).isNone && !complete i d.day
  | _ => false


def check (doc : Document Key Person) (c : Case Key Person) (d : Moment)
    (complete : Key → Nat → Bool) :=
  if backwards doc then Reply.reversed
  else if openFact doc c d complete then .incompleteEvent
  else .measured (inspect doc c d)

theorem amount (doc c d m n) :
    check doc c d m = .measured (.nominal n) ↔
      backwards doc = false ∧ openFact doc c d m = false ∧
      ∃ t, doc.review = .ok (.independent t) ∧
      ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩) = .ok (some w) ∧
        w.first ≤ d.day ∧ d.day ≤ w.last ∧ t.issued ≤ d.day ∧
        Settlement.Calculates c.observed d.day t.quantity n := by
  rw [←documented]
  cases e : backwards doc <;> cases g : openFact doc c d m <;> simp [check,e,g]

def term := {bankDoc with validity:=some ⟨.event 99,.daysFromStart 5 (by decide)⟩}
def started := {sent with event:=fun k => ⟨if k=99 then some 5 else none,none⟩}
def dynamic := {term with quantity:=some (.observed 7)}
def priced := {started with observed:=fun k d => if k = 7 then some (if d < 8 then 70 else 50) else none}
def known (k d : Nat) := k == 99 && decide (d ≤ 15)
def probe (d : Nat) := check term started ⟨d,1⟩ known

theorem periods :
    report {bankDoc with issueDate:=some 21} = [0,11,0] ∧
    check {bankDoc with issueDate:=some 21} sent ⟨21,1⟩ known = .reversed ∧
    report term = [1,0,400] ∧
    check term sent ⟨6,1⟩ known = .measured .outside ∧
    check term sent ⟨6,1⟩ (fun _ _ => false) = .incompleteEvent ∧
    probe 4 = .measured .outside ∧ probe 5 = .measured .missingHistory ∧
    probe 6 = .measured (.nominal 400) ∧ probe 10 = .measured (.nominal 400) ∧
    probe 11 = .measured .outside ∧
    check dynamic started ⟨7,1⟩ known = .measured .unresolved ∧
    check dynamic priced ⟨7,1⟩ known = .measured (.nominal 70) ∧
    check dynamic priced ⟨8,1⟩ known = .measured (.nominal 50) := by
  repeat' first | apply And.intro | rfl


def contrary (doc : Document Key Person) (c : Case Key Person) :=
  match doc.issueDate, doc.validity with
  | some a, some ⟨_,.dated last⟩ => decide (c.calendar.lastDay last < a)
  | _,_ => false

def afterCalendar (doc : Document Key Person) (c : Case Key Person) (d : Moment)
    (complete : Key → Nat → Bool) :=
  if contrary doc c then Reply.reversed
  else if openFact doc c d complete then .incompleteEvent
  else .measured (inspect doc c d)

def both (doc c d complete) := (check doc c d complete,afterCalendar doc c d complete)

theorem dateOrder (doc c) (h : backwards doc=false) : contrary doc c=false := by
  cases a : doc.issueDate <;> cases p : doc.validity <;> simp [contrary,a,p]
  rename_i i v
  cases v with
  | mk start expiry =>
    cases expiry with
    | daysFromStart => rfl
    | dated last =>
      have k := (c.calendar.firstOpenAtOrAfter last).1
      simp [backwards,a,p] at h
      simp
      omega

theorem same (doc c d m) (h : backwards doc=false) :
    check doc c d m=afterCalendar doc c d m := by simp [check,afterCalendar,h,dateOrder doc c h]

theorem conflict (doc c d m) :
    check doc c d m≠afterCalendar doc c d m ↔
      backwards doc=true ∧ contrary doc c=false := by
  cases h : backwards doc
  · simp [same doc c d m h]
  cases f : contrary doc c <;> cases e : openFact doc c d m <;>
    simp [check,afterCalendar,h,f,e]

theorem calendarAmount (doc c d m n) :
    afterCalendar doc c d m = .measured (.nominal n) ↔
      contrary doc c = false ∧ openFact doc c d m = false ∧
      ∃ t, doc.review = .ok (.independent t) ∧
      ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩) = .ok (some w) ∧
        w.first ≤ d.day ∧ d.day ≤ w.last ∧ t.issued ≤ d.day ∧
        Settlement.Calculates c.observed d.day t.quantity n := by
  rw [←documented]
  cases e : contrary doc c <;> cases g : openFact doc c d m <;> simp [afterCalendar,e,g]

def closed (i d : Nat) (days : List Nat) :=
  let doc := {bankDoc with issueDate:=some i}
  let c := {proof [{Sent.send .dispatched 1 with atTime:=⟨i,1⟩}] with calendar:=⟨days⟩}
  both doc c ⟨d,1⟩ known

theorem holiday :
    closed 21 21 [20]=(.reversed,.measured (.nominal 400)) ∧
    closed 21 22 [20]=(.reversed,.measured .outside) ∧
    closed 21 21 []=(.reversed,.reversed) ∧
    closed 22 22 [20]=(.reversed,.reversed) ∧
    closed 20 21 [20]=(.measured (.nominal 400),.measured (.nominal 400)) ∧
    closed 21 22 [20,21]=(.reversed,.measured (.nominal 400)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Intake.Duration
