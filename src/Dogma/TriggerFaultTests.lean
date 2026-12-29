import Dogma.TriggerFaultGround
import Dogma.GuaranteeTriggerTests

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace Dogma.Guarantee.Call.Trigger.Fault.Check

def due : Moment := ⟨8,2⟩
def callTime : Moment := ⟨9,1⟩
def lot (i : Nat) (n := 100) : Item Dogma.Delivery := ⟨27,7,⟨8,i⟩,⟨11,2,1,.thing 73,n⟩⟩
def goods (i : Nat) : Context :=
  {Trial.c with debt := {builder with object := .thing 73}, receipts := [lot i], qualityDefect := .yes}



theorem lateQuality :
    (Trial.check (goods 2) .defective).1 = some .yes ∧
    volume (goods 3).debt callTime (goods 3).receipts = 100 ∧
    Trace.ordered (goods 3).receipts = true ∧
    (Trial.check (goods 3) .defective).1 = some .no ∧
    (Trial.check (goods 3) .defaulted).1 = some .yes ∧
    (Trial.check {goods 3 with complete := .unknown} .defective).1 = some .unknown ∧
    (Trial.check Trial.c .defaulted).1 = some .yes := by
  repeat' first | apply And.intro | rfl

theorem other :
    (Trial.check Trial.ok (.another 33) {Trial.a with actual := 49}).1 = some .yes ∧
    (Trial.check Trial.ok (.another 33) {Trial.a with actual := 50}).1 = some .no ∧
    (Trial.check Trial.ok (.another 33) {Trial.a with person := 4}).1 = some .unknown ∧
    (Trial.check Trial.ok (.another 33) {Trial.a with caused := .conflict}).1 = some .conflict ∧
    occurs bank Trial.ok callTime Trial.a 15 (.another 33) = none ∧
    (Trial.check Trial.ok (.another 33)).2.2.2 = some (0,0,100) := by
  repeat' first | apply And.intro | rfl

def shipment (i : Nat) : History := ⟨goods i,27,due,[],.yes,.yes,Trial.a⟩
def prompt := shipment 2
def moved := shipment 3
def inspected := {moved with found := ⟨8,3⟩}
def proper := {prompt with c := {prompt.c with qualityDefect := .no}}
def cover (rs : List Clause) : Cover := ⟨5,14,rs⟩
def performance := cover [.delay .deadline,.delay .current,.defectByDue,.defectByCall,.uncured]
def report (h : History) (p := performance) := examine Trial.x p h (some amended)

theorem shift :
    Review.point Trial.x.filed = callTime ∧
    count prompt.c due = some ⟨100,0,0⟩ ∧
    count moved.c due = some ⟨0,100,0⟩ ∧ count moved.c callTime = some ⟨100,0,0⟩ ∧
    missing moved.c due = .yes ∧ delay moved due .deadline = .no ∧
    delay moved callTime .deadline = .yes ∧ delay moved callTime .current = .no ∧
    quality moved due = .no ∧ quality moved callTime = .unknown ∧
    (report prompt).matched = [.defectByDue,.defectByCall,.uncured] ∧
    (report moved).matched = [.delay .deadline] ∧
    (report moved (cover [.defectByCall])).matched = [] := by
  repeat' first | apply And.intro | rfl



theorem one_fact :
    quality inspected due = .no ∧ quality inspected callTime = .yes ∧
    (report inspected).matched = [.delay .deadline,.defectByCall,.uncured] ∧
    (report inspected (cover [.defectByDue])).matched = [] ∧
    (report inspected (cover [.defectByCall])).matched = [.defectByCall] ∧
    quality {inspected with found := ⟨9,2⟩} callTime = .unknown ∧
    quality {inspected with found := callTime} callTime = .yes := by
  repeat' first | apply And.intro | rfl



theorem found_later :
    let later := {prompt with found := ⟨8,3⟩}
    quality later due = .unknown ∧ quality later callTime = .yes ∧
    (report later).matched = [.defectByCall,.uncured] ∧
    (report {later with c := {later.c with qualityDefect := .unknown}}).matched = [] := by
  repeat' first | apply And.intro | rfl

def partialLot := {prompt with c := {prompt.c with receipts := [lot 2 40]}}
def splitLots := {moved with c := {moved.c with
  receipts := [{lot 2 40 with uid := 26},lot 3 60]}}



theorem wrong_lot :
    count partialLot.c due = some ⟨40,60,0⟩ ∧
    (report partialLot).matched = performance.alternatives ∧
    count splitLots.c due = some ⟨40,60,0⟩ ∧
    count splitLots.c callTime = some ⟨100,0,0⟩ ∧
    bad splitLots.c callTime = .yes ∧ quality splitLots due = .unknown ∧
    quality splitLots callTime = .unknown ∧ (report splitLots).matched = [.delay .deadline] ∧
    quality {splitLots with lot := 26} due = .yes ∧
    quality {splitLots with found := ⟨8,3⟩} callTime = .yes := by
  repeat' first | apply And.intro | rfl

def repair (t : Moment) : Item Key := ⟨80,7,t,27⟩
def fixedAt (t : Moment) := {prompt with fixes := [repair t]}
def fixedNow := fixedAt callTime
def fixedLater := fixedAt ⟨9,2⟩

theorem boundary :
    state fixedLater callTime .cured = .no ∧ state fixedLater callTime .outstanding = .yes ∧
    state fixedNow callTime .cured = .yes ∧ state fixedNow callTime .outstanding = .no ∧
    (report fixedLater).matched = [.defectByDue,.defectByCall,.uncured] ∧
    (report fixedNow).matched = [.defectByDue,.defectByCall] ∧
    state (fixedAt ⟨8,1⟩) callTime .cured = .no ∧
    state (fixedAt due) callTime .cured = .no ∧
    state {prompt with fixes := [{repair callTime with what := 26}]} callTime .cured = .no ∧
    state {prompt with fixes := [{repair callTime with deal := 8}]} callTime .cured = .no ∧
    state {prompt with fixes := [{repair callTime with uid := 27}]} callTime .cured = .conflict ∧
    state {prompt with fixesComplete := .unknown} callTime .outstanding = .unknown ∧
    state {fixedNow with fixesComplete := .unknown} callTime .cured = .yes := by
  repeat' first | apply And.intro | rfl

theorem limits :
    delay {moved with free := .unknown} callTime .deadline = .unknown ∧
    delay {moved with free := .no} callTime .deadline = .no ∧
    count {moved.c with complete := .unknown} due = none ∧
    quality {prompt with c := {prompt.c with complete := .unknown}} callTime = .yes ∧
    quality {prompt with c := {prompt.c with receipts := [lot 1,lot 2]}} callTime = .conflict ∧
    quality {prompt with c := {prompt.c with qualityDefect := .conflict}} callTime = .conflict ∧
    quality {prompt with c := {prompt.c with receipts := [{lot 2 with deal := 8}]}} callTime = .no ∧
    fact bank prompt ⟨8,1⟩ .defectByDue = .unknown ∧
    (report {prompt with c := {prompt.c with request := {Guarantee.order with contract := 8}}}).matched = [] := by
  repeat' first | apply And.intro | rfl

def insured := cover (performance.alternatives ++ [.risk 33])
def lossCase (a : Other) := report {proper with other := a} insured

theorem risk_alone :
    (report proper).matched = [] ∧ (report proper insured).matched = [.risk 33] ∧
    (report proper {insured with code := 15}).matched = [] ∧
    (report proper {insured with instrument := 6}).matched = [] ∧
    (lossCase {Trial.a with key := 34}).matched = [] ∧
    (lossCase {Trial.a with caused := .no}).matched = [] ∧
    (lossCase {Trial.a with contract := 8}).matched = [] ∧
    (lossCase {Trial.a with person := 2}).matched = [] ∧
    (lossCase {Trial.a with date := ⟨9,2⟩}).matched = [] ∧
    (lossCase {Trial.a with date := callTime}).matched = [.risk 33] ∧
    (lossCase {Trial.a with actual := 50}).matched = [] ∧
    (lossCase {Trial.a with actual := 49}).matched = [.risk 33] ∧
    (report moved insured).matched = [.delay .deadline,.risk 33] ∧
    (report prompt insured).matched = [.defectByDue,.defectByCall,.uncured,.risk 33] := by
  repeat' first | apply And.intro | rfl



theorem old_inspection :
    (Trial.check prompt.c .defective).2.2.2 = some (0,0,100) ∧
    (Trial.check proper.c .defective).2.2.2 = some (0,0,100) ∧
    (report prompt (cover [.defectByCall])).matched = [.defectByCall] ∧
    (report proper (cover [.defectByCall])).matched = [] ∧
    (report moved (cover [.defectByCall])).form = true ∧
    (report moved (cover [.defectByCall])).established = [] := by
  repeat' first | apply And.intro | rfl

def onLetter (l : Option Request) := examine Trial.x insured proper l
def silentLetter := {amended with main := {amended.main with annexes := [act]}}

theorem paper :
    onLetter none = ⟨false,false,false,false,false,[.risk 33],[]⟩ ∧
    onLetter (some silentLetter) = ⟨true,false,true,false,true,[.risk 33],[]⟩ ∧
    onLetter (some amended) = ⟨true,true,true,true,true,[.risk 33],[.risk 33]⟩ ∧
    report proper = ⟨true,true,true,true,true,[],[]⟩ ∧
    (onLetter (some {amended with requested := 0})).matched = [] ∧
    (onLetter (some {amended with ground := 15,bodyStates := [15]})).matched = [] ∧
    (onLetter (some {amended with main := {amended.main with toParty := 9}})).matched = [] ∧
    (examine {Trial.x with filed := ⟨9,2⟩} insured proper (some amended)).matched = [] ∧
    (examine {Trial.x with terms := {}} insured proper (some file)).matched = [.risk 33] := by
  repeat' first | apply And.intro | rfl



theorem not_always :
    Presented Trial.x (some amended) ∧ Ground bank insured proper callTime (.risk 33) ∧
    ¬ Late proper callTime .deadline ∧ ¬ Defective proper due ∧ ¬ Defective proper callTime ∧
    ¬ (∀ r ∈ (report proper insured).matched, ordinary r = true) := by
  have m : Clause.risk 33 ∈ (report proper insured).matched := by rw [risk_alone.2.1]; simp
  obtain ⟨doc,g⟩ := (matched_iff ..).mp m
  refine ⟨doc,g,?_,?_,?_,fun all => ?_⟩
  · rw [← delay_iff]; decide
  · rw [← quality_iff]; decide
  · rw [← quality_iff]; decide
  · exact Bool.false_ne_true (all _ m)

end Dogma.Guarantee.Call.Trigger.Fault.Check
