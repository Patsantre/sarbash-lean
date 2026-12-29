import Dogma.ConductPartsScope
import Dogma.DemandPurposeTests



set_option autoImplicit false
namespace Dogma.ConductParts.Tests
open Faith.Particular Faith.Particular.Purpose

def terms : Quality.Order := {Purpose.Tests.terms with atPlace := [⟨.term,9⟩,⟨.law,9⟩]}
def splitTerm : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,Origin.b.key,some 2,some 2⟩],.citation,.ordinary⟩
def receivedAt (x : Item Delivery) : Quality.Event := ⟨x,9,true⟩
def left := receivedAt first
def right := receivedAt half
def whole := receivedAt paid
def series (xs : List Quality.Event) : Series := ⟨terms,splitTerm,xs⟩
def two := series [left,right]
def single := series [whole]
def file (s : Series) : Record := {Purpose.Tests.folder with history := s.receipts}
def strict (s : Series) := joined s (file s) .illustration
def raw (s : Series) := report s (file s) .illustration
def count (s : Series) (t : Moment) := balance s.order.claim t s.receipts

theorem realized :
    Aligned two (file two) ∧ Exact two ∧ Before two (file two) ∧
    formal (file two) = true ∧ complete two ⟨1,0⟩ = true ∧
    count two ⟨2,1⟩ = ⟨2,2,0⟩ ∧ count two ⟨3,1⟩ = ⟨4,0,0⟩ ∧
    strict two = [Purpose.Tests.blame] ∧ strict single = [Purpose.Tests.blame] := by
  refine ⟨(aligned_iff ..).mp rfl,(exact_iff ..).mp rfl,
    ((byCall_iff two (file two)).mp rfl).2,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem two_vs_one (m : Purpose.Mode) :
    joined two (file two) m = one Purpose.Tests.folder terms whole m := by
  obtain ⟨l,x,t,_⟩ := realized
  have v : Aligned single Purpose.Tests.folder := (aligned_iff ..).mp rfl
  have w : Exact single ∧ Before single Purpose.Tests.folder := (byCall_iff ..).mp rfl
  rw [← preserves_one Purpose.Tests.folder terms whole m splitTerm]
  exact replace_parts l x t v w.1 w.2 rfl m

theorem purposes :
    observe two (file two) (.evidence .unknown) =
      [(true,false,Purpose.Tests.neutral),(true,true,Purpose.Tests.blame)] ∧
    joined two (file two) (.evidence .yes) = [Purpose.Tests.blame] ∧
    joined two (file two) (.evidence .no) = [Purpose.Tests.neutral] ∧
    joined two (file two) (.evidence .conflict) = [] ∧
    one (file two) terms whole .illustration = [] ∧
    (Quality.inspect .together terms left).quantity = false ∧
    (Quality.inspect .together terms right).quantity = false := by
  repeat' first | apply And.intro | rfl

def moved := series [{left with place := 8},right]
def movedLast := series [left,{right with place := 8}]
def conflict := {two with order := {terms with atPlace := [⟨.term,9⟩,⟨.law,8⟩]}}
def gap := {two with order := {terms with atPlace := []}}

theorem places :
    strict moved = [] ∧ strict movedLast = [] ∧ raw moved = [Purpose.Tests.blame] ∧
    observe moved (file two) .illustration = [(false,true,Purpose.Tests.blame)] ∧
    strict conflict = [] ∧ strict gap = [] ∧
    (Quality.inspect .together conflict.order right).place = .conflict ∧
    (Quality.inspect .together gap.order right).place = .unknown := by
  repeat' first | apply And.intro | rfl

def secondAt (t : Moment) := series [left,receivedAt {half with time := t}]
def earlierDue (i : Nat) :=
  {secondAt ⟨3,i⟩ with order := {terms with due := ⟨3,0⟩}}
def after := secondAt ⟨3,3⟩
def alsoDue := {after with order := {terms with due := ⟨3,3⟩}}
def partialAccount : Answer := (⟨2,2,0⟩,false,false)

theorem times :
    strict (earlierDue 0) = [Purpose.Tests.blame] ∧ strict (earlierDue 1) = [] ∧
    raw (earlierDue 1) = [Purpose.Tests.blame] ∧ raw (secondAt ⟨3,2⟩) = [] ∧
    raw after = [partialAccount] ∧ strict after = [] ∧
    complete alsoDue ⟨1,0⟩ = true ∧ strict alsoDue = [] ∧
    raw alsoDue = [partialAccount] ∧ count alsoDue ⟨3,3⟩ = ⟨4,0,0⟩ := by
  repeat' first | apply And.intro | rfl

def voluntary := {two with policy := {splitTerm with provisions := []}}
def noFirst := series [{left with received := false},right]
def clash := {two with policy := {splitTerm with together := true}}
def wrongDay := {two with policy := {splitTerm with
  provisions := [⟨.terms,Origin.b.key,some 3,some 2⟩]}}

theorem taking :
    strict voluntary = [] ∧ raw voluntary = [Purpose.Tests.blame] ∧
    strict wrongDay = [] ∧ strict clash = [] ∧
    Instalments.decidePart .ordinary (voluntary.policy.forDebt terms.claim) first = .mayRefuse ∧
    Instalments.decidePart .ordinary (clash.policy.forDebt terms.claim) first = .clash ∧
    checkRow two right = true ∧ Instalments.mustTake splitTerm terms.claim half = false ∧
    aligned noFirst (file two) = false ∧ strict noFirst = [] ∧ raw noFirst = [partialAccount] ∧
    exact (series []) = false := by
  repeat' first | apply And.intro | rfl

def switch (w : Delivery) := series [left,receivedAt {half with what := w}]
def foreignPayee := receivedAt {half with what := {half.what with recipient := 21}}
def different := series [left,foreignPayee]
def more := switch {half.what with units := 3}

theorem amountAndParties :
    strict different = [] ∧ raw different = [partialAccount] ∧
    raw (switch {half.what with giver := 11}) = [partialAccount] ∧
    raw (switch {half.what with object := .money 2}) = [partialAccount] ∧
    raw (switch {half.what with forKey := 4}) = [partialAccount] ∧
    raw (switch {half.what with units := 0}) = [partialAccount] ∧
    raw more = [(⟨4,0,1⟩,false,true)] ∧ strict more = [] ∧
    strict (series [receivedAt over]) = [] ∧ raw (series [receivedAt over]) = [(⟨4,0,1⟩,false,true)] := by
  repeat' first | apply And.intro | rfl



theorem no_converse :
    ∃ s, Aligned s (file s) ∧ Before s (file s) ∧
      report s (file s) .illustration = [Purpose.Tests.blame] ∧ ¬ Exact s := by
  refine ⟨moved,(aligned_iff ..).mp rfl,?_,rfl,?_⟩
  · exact realized.2.2.1
  · rw [← exact_iff]
    exact Bool.false_ne_true

def repeated := series [left,left]
def reused := series [left,receivedAt {half with uid := first.uid}]
def lateCopy := series [whole,receivedAt {paid with time := ⟨3,3⟩}]
def fake := series [left,{left with received := false},right]
def withZero := series [left,receivedAt
  {first with uid := 3,time := ⟨2,2⟩,what := {first.what with units := 0}},right]

theorem replay :
    count repeated ⟨3,1⟩ = ⟨4,0,0⟩ ∧ strict repeated = [] ∧ raw repeated = [] ∧
    raw reused = [] ∧ raw (series [right,left]) = [] ∧
    (file fake).history = (file two).history ∧ raw fake = [] ∧
    outcomes (file lateCopy) .illustration = [Purpose.Tests.blame] ∧ raw lateCopy = [] ∧
    report two Purpose.Tests.folder .illustration = [] ∧
    report single (file two) .illustration = [] ∧
    raw withZero = [Purpose.Tests.blame] ∧ strict withZero = [] := by
  repeat' first | apply And.intro | rfl

def penny (id pos : Nat) := receivedAt
  {first with uid := id,time := ⟨2,pos⟩,what := {first.what with units := 1}}
def three (venue : Nat) : Series :=
  {two with
    rows := [penny 2 1,{penny 3 2 with place := venue},right],
    policy := {splitTerm with provisions := [⟨.terms,3,some 2,some 1⟩]}}

theorem middle :
    strict (three 9) = [Purpose.Tests.blame] ∧ strict (three 8) = [] ∧
    raw (three 8) = [Purpose.Tests.blame] ∧
    (file (three 8)).history = (file (three 9)).history := by
  repeat' first | apply And.intro | rfl

def wrongPacket : Record :=
  {file two with packet := {Purpose.Tests.filing with requested := 3}}
def wrongCover : Record :=
  {file two with cover := {protection with document := {promised with secured := 99}}}
def wrongDebt : Record :=
  {file two with cover := {protection with secured := {Origin.b with basis := .injury}}}

theorem limits :
    complete two wrongPacket.cover.arose = true ∧ byCall two wrongPacket = true ∧
    aligned two wrongPacket = true ∧ formal wrongPacket = false ∧
    joined two wrongPacket .illustration = [] ∧
    formal wrongCover = false ∧ joined two wrongCover .illustration = [] ∧
    outcomes wrongDebt .illustration = [Purpose.Tests.blame] ∧
    aligned two wrongDebt = false ∧ report two wrongDebt .illustration = [] ∧
    complete two first.time = false ∧
    complete {two with order := {terms with claim := {Origin.b with source := first.uid}}}
      ⟨1,0⟩ = false := by
  repeat' first | apply And.intro | rfl

def agency (c : Recipient.Capacity) : Recipient.File :=
  ⟨Origin.b,[⟨21,20,3,7,c⟩],[],true⟩

theorem credentials :
    recipient different (agency .valid) foreignPayee = some (true,true) ∧
    recipient different (agency .forged) foreignPayee = some (false,false) ∧
    recipient different (agency (.revoked false false true)) foreignPayee = some (false,true) ∧
    recipient different (agency (.period ⟨2,1⟩ ⟨3,1⟩)) foreignPayee = some (false,false) ∧
    recipient two (agency .valid) foreignPayee = none ∧
    recipient different {agency .valid with bond := {Origin.b with key := 8}} foreignPayee = none ∧
    exact different = false ∧ regard different 10 21 = false ∧
    raw different = [partialAccount] := by
  repeat' first | apply And.intro | rfl

def grant : Item Third.Grant := ⟨16,7,⟨2,2⟩,⟨.agreement,21,.left⟩⟩

theorem outsiderAndParties :
    regard two 20 10 = true ∧ regard two 10 20 = true ∧
    regard two 20 30 = false ∧ regard two 10 21 = false ∧
    grounds two [] 21 10 ⟨3,1⟩ .agreement = some [] ∧
    grounds two [grant] 21 10 ⟨2,1⟩ .agreement = some [] ∧
    grounds two [grant] 21 10 ⟨3,1⟩ .agreement = some [grant] ∧
    grounds two [grant] 21 20 ⟨3,1⟩ .agreement = some [] ∧
    grounds two [grant] 21 10 ⟨3,1⟩ .statute = some [] ∧
    grounds two [{grant with deal := 8}] 21 10 ⟨3,1⟩ .agreement = some [] ∧
    grounds two [grant,grant] 21 10 ⟨3,1⟩ .agreement = none := by
  repeat' first | apply And.intro | rfl



theorem distinctBases :
    grounds different [grant] 21 10 half.time .agreement = some [grant] ∧
    recipient different (agency .none) foreignPayee = some (false,false) ∧
    grounds different [] 21 10 half.time .agreement = some [] ∧
    recipient different (agency .valid) foreignPayee = some (true,true) ∧
    Faith.rent Faith.writer .open 120 .yes = ⟨true,.yes⟩ ∧
    Faith.rent Faith.writer (.band 90 110) 120 .yes = ⟨false,.yes⟩ := by
  repeat' first | apply And.intro | rfl



theorem stronger :
    strict voluntary = [] ∧
    strict {voluntary with policy := {voluntary.policy with threshold := .strengthen}} =
      [Purpose.Tests.blame] ∧
    strict {voluntary with policy := {voluntary.policy with
      threshold := .strengthen, inconvenience := true}} = [] := by
  repeat' first | apply And.intro | rfl



theorem unresolved :
    observe different (file different) (.evidence .unknown) =
      [(false,false,partialAccount),(false,true,partialAccount)] ∧
    report different (file different) (.evidence .unknown) =
      [partialAccount,partialAccount] ∧
    Evidence.conclude (observe different (file different) (.evidence .unknown))
      (fun x => x.2.1) = .unknown := by
  repeat' first | apply And.intro | rfl

end Dogma.ConductParts.Tests
