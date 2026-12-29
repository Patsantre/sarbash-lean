import Dogma.MixedBan
import Dogma.AbstainChoiceTests



set_option autoImplicit false
namespace Dogma.Alternative.MixedBan.Tests
open Abstain

def money : Act := ⟨.doAct,.money 2,100⟩
def thing : Act := ⟨.doAct,.thing 9,1⟩
def ban : Act := ⟨.abstain,.shop 4 9,1⟩
def other : Act := ⟨.abstain,.shop 4 8,1⟩
def due : Moment := ⟨5,9⟩
def turn : Moment := ⟨5,10⟩
def start : Moment := ⟨6,1⟩
def mid : Moment := ⟨6,3⟩
def finish : Moment := ⟨6,5⟩
def later : Moment := ⟨6,6⟩
def via (p : To) : Parts.Rules :=
  { Trials.same55 with
    a := {Trials.same55.a with grantTo := some ⟨.contract,p⟩}
    policy := fun _ => {Parts.Trials.contractPart with provisions := [⟨.terms,51,none,none⟩]} }
def third := via (.outsider 37)
def creditor := via .creditor
def express := {third with view := {after := .expression}}
def extended := Interpretation.commonEnd finish
def old := Interpretation.strict .completion
def free := some (Clock.Decision.decided (.selectOne 11))
def done := some (Clock.Decision.decided .discharged)
def picked := some (Stage.fixed (.silent finish ban))
def kept := some (Pick.silent finish ban,Status.restraint .completed)
def register : Span := ⟨.register 702 51,⟨1,0⟩,later⟩
def watch (i : Act) := Span.mk (.conduct 11 i.object)
def log : History := ⟨start,finish,[register,watch ban start finish],[]⟩
def say := Returned.Negative.tell third.a ban turn 44
def give (i : Act) (whenAt : Moment) := Returned.supply third.a i whenAt 46
def did (i : Act) (u : Moment) (actor := 11) : Item Deed := ⟨91,0,u,⟨actor,i.object⟩⟩
def onlyWords := {log with spans := [register]}
def violation (u : Moment) := {log with deeds := [did ban u]}



theorem witnesses :
    Scope log finish third [] extended ∧ Scope log finish creditor [] extended ∧
    Kept third.a log finish ban ∧
    (∀ g (p : Pick), p.act = ban → inspect log finish third g [] ≠ some (.fixed p)) := by
  have c : Scope log finish third [] extended := (enabled_iff ..).mp rfl
  refine ⟨c,(enabled_iff ..).mp rfl,(kept_iff third.a log finish ban rfl).mp rfl,?_⟩
  intro g p eq
  exact strictExcludes _ _ _ _ c.kinds.1 c.miss c.perf g p (by rw [eq]; rfl)

theorem twoReadings :
    third.a.acts = [money,thing,ban] ∧
    stage log due third [] extended = some (.power 37) ∧
    stage log due creditor [] extended = some (.power 23) ∧
    stage log turn creditor [] extended = some (.power 11) ∧
    may log turn third .completion [] 11 ban = true ∧
    may log turn third .completion [] 11 money = true ∧
    may log turn third .completion [] 11 thing = true ∧
    stage log mid third [] extended = some (.power 11) ∧
    report log mid third [] = none ∧
    report log finish third [] = some [ban] ∧
    decision log finish third [] old = free ∧
    stage log finish third [] old = some (.power 11) ∧
    stage log finish third [] extended = picked ∧
    outcome log finish creditor [] extended = kept ∧
    decision log finish third [] extended = done ∧
    decision log finish creditor [] extended = done ∧
    decision log later third [] (.commonEnd later) = free := by
  repeat' first | apply And.intro | rfl

theorem useRules :
    stage log finish third [] extended = picked ∧
    decision log finish creditor [] extended = done ∧
    required third.a [ban,money] = false := by
  obtain ⟨a,b,_⟩ := witnesses
  exact ⟨(byAuthority log finish third [] a.kinds a.perf a.miss.1 a.start a.no ban).mpr
      ⟨rfl,rfl⟩,
    (paidAtEnd log creditor [] b.kinds b.miss b.perf b.no b.start).mpr ⟨ban,rfl⟩,rfl⟩



theorem words :
    decision log finish third [say] old = free ∧
    stage onlyWords turn third [say] extended = some (.power 11) ∧
    report onlyWords finish third [say] = none ∧
    stage onlyWords finish third [say] extended = none ∧
    decision onlyWords finish third [say] extended = none ∧
    stage onlyWords turn express [say] extended = some (.fixed (.regular say)) ∧
    decision onlyWords turn express [say] extended = some (.decided (.claim (owes third.a ban))) ∧
    outcome onlyWords finish express [say] extended = some (.regular say,.restraint .incompleteData) ∧
    decision onlyWords finish express [say] extended = none ∧
    decision log finish express [say] extended = done ∧
    outcome (violation finish) finish express [say] extended =
      some (.regular say,.restraint .violation) ∧
    decision (violation finish) finish express [say] extended = none ∧
    stage (violation finish) finish third [say] extended = some (.power 11) ∧
    stage log finish third [say] extended = picked := by
  repeat' first | apply And.intro | rfl

def outsiderSays (u : Moment) : Event := ⟨82,702,u,⟨51,37,money,.oral 11 true⟩⟩
def creditorSays : Event := ⟨83,702,due,⟨51,23,thing,.oral 11 false⟩⟩
def spanning (s : Moment) := {log with start := s, spans := [register,watch ban s finish]}



theorem foreignPeriod :
    report (spanning due) finish third [] = some [ban] ∧
    may (spanning due) finish third .completion [] 11 ban = true ∧
    decision (spanning due) finish third [] extended = free ∧
    decision (spanning due) finish creditor [] extended = free ∧
    decision (spanning ⟨4,7⟩) finish third [] extended = free ∧
    decision (spanning turn) finish third [] extended = done ∧
    stage log finish third [outsiderSays due] extended = some (.fixed (.regular (outsiderSays due))) ∧
    stage log finish creditor [creditorSays] extended = some (.fixed (.regular creditorSays)) ∧
    decision log finish third [outsiderSays due] extended = some (.decided (.claim (owes third.a money))) ∧
    stage log finish third [outsiderSays turn] extended = picked := by
  repeat' first | apply And.intro | rfl

def gapLog := {log with spans :=
  [register,watch ban start ⟨6,2⟩,watch ban ⟨6,4⟩ finish]}
def foreignLog := {log with spans := [register,⟨.conduct 37 ban.object,start,finish⟩]}
def noRegister := {log with spans := [watch ban start finish]}
def two := {third with a := {third.a with acts := [other,money,ban,thing]}}
def twoLog := {log with spans := watch other start finish :: log.spans}
def oneLeft := {twoLog with deeds := [did other mid]}
def noneLeft := {twoLog with deeds := [did other mid,{did ban finish with uid := 92}]}

theorem missingAndSeveral :
    report gapLog finish third [] = none ∧
    decision gapLog finish third [] extended = none ∧
    decision foreignLog finish third [] extended = none ∧
    decision noRegister finish third [] extended = none ∧
    decision log finish two [] extended = none ∧
    report twoLog finish two [] = some [other,ban] ∧
    decision twoLog finish two [] extended = free ∧
    report oneLeft finish two [] = some [ban] ∧
    decision oneLeft mid two [] extended = free ∧
    stage oneLeft finish two [] extended = picked ∧
    report noneLeft finish two [] = some [] ∧
    decision noneLeft finish two [] extended = free ∧
    decision (violation start) finish creditor [] extended = free ∧
    decision (violation finish) finish third [] extended = free ∧
    decision (violation later) later third [] extended = done ∧
    decision {log with deeds := [did ban mid 37]} finish third [] extended = done := by
  repeat' first | apply And.intro | rfl

def part (u : Moment) : Event := ⟨88,702,u,⟨51,11,money,.conduct ⟨51,11,23,money.object,40⟩⟩⟩
def firstPart := {third with trigger := .first}
def refused := {third with accepted := fun _ => false}
def cash := give money turn
def thingAtEnd := give thing finish
def after := give money later



theorem challenge :
    report log finish third [part turn] = some [ban] ∧
    may log finish third .completion [part turn] 11 ban = true ∧
    clear finish third [part turn] = false ∧
    decision log finish third [part turn] extended = free ∧
    decision log finish third [part due] extended = free ∧
    decision log finish firstPart [part turn] extended =
      some (.decided (.claim {owes third.a money with units := 60})) ∧
    decision log finish refused [part turn] extended = done ∧
    decision log finish third [cash] old = done ∧
    report log finish third [cash] = some [ban] ∧
    stage log finish third [cash] extended = some (.fixed (.regular cash)) ∧
    decision log finish third [cash] extended = done ∧
    stage log finish creditor [thingAtEnd] extended = some (.fixed (.regular thingAtEnd)) ∧
    decision log finish creditor [thingAtEnd] extended = done ∧
    decision log finish third [cash,cash] extended = some .duplicate := by
  repeat' first | apply And.intro | rfl



theorem latePayment :
    stage log finish third [after] extended = picked ∧
    stage log later third [after] old = some (.fixed (.regular after)) ∧
    stage log later third [after] extended = picked ∧
    outcome log later third [after] extended = kept ∧
    decision log later third [after] extended = done ∧
    (∀ ds, demands log later third [after] extended ds = false) ∧
    demands log finish third [outsiderSays due] extended [(owes third.a money).answer] = true ∧
    demands log finish third [outsiderSays due] extended
      [(owes third.a money).answer,(owes third.a ban).answer] = false := by
  have before : stage log finish third [after] extended = picked := rfl
  have b : Base log later third [after] := (base_iff ..).mp rfl
  have k := noSecond log finish third [after] extended witnesses.1.kinds.1 ban later before rfl b
  exact ⟨before,rfl,persists _ _ _ _ _ _ _ before rfl b,k.1,k.2.2.1,k.2.2.2,rfl,rfl⟩



theorem previous :
    stage (Trials.empty55 Trials.far) Trials.far Trials.same55 [] (.commonEnd Trials.last) =
      some (.power 23) ∧
    outcome (Trials.empty55 Trials.far) Trials.far Trials.same55 [] (.commonEnd Trials.last) = none ∧
    stage Trials.twoGone Trials.due Trials.combined [] (.commonEnd Trials.due) =
      some (.power 10) ∧
    stage Trials.twoGone Trials.due Trials.combined [] (.strict .first) = some (.power 10) ∧
    outcome Trials.oneB Trials.last Trials.defT [] (.commonEnd Trials.last) =
      some (.silent Trials.last Trials.A,.restraint .completed) ∧
    stage Trials.oneB Trials.middle Trials.defT [] (.strict .first) =
      some (.fixed (.silent Trials.middle Trials.A)) := by
  repeat' first | apply And.intro | rfl



def otherAct := {third with a := {third.a with grantTo := some ⟨.otherAct,.creditor⟩}}
def shortView := {otherAct with view := {reading := .short}}

theorem grantMatters :
    report log finish otherAct [] = report log finish shortView [] ∧
    stage log due otherAct [] extended = some (.power 23) ∧
    stage log due shortView [] extended = some (.power 11) ∧
    stage log finish otherAct [] extended = picked ∧
    stage log finish shortView [] extended = some (.power 23) ∧
    profile log finish third [] = none ∧ report log finish third [] = some [ban] ∧
    profile Trials.oneB Trials.last Trials.defT [] = some (.oneKept Trials.A) ∧
    report Trials.oneB Trials.last Trials.defT [] = some [Trials.A] := by
  repeat' first | apply And.intro | rfl



theorem attempts :
    decision onlyWords finish third [give ban turn] extended = none ∧
    decision (violation mid) finish third [give ban turn] extended = free ∧
    decision log finish third [give ban turn] old = free ∧
    decision {oneLeft with spans := log.spans} finish two [] extended = none ∧
    stage log finish third [give money finish] extended =
      some (.fixed (.regular (give money finish))) ∧
    decision gapLog later third [after] extended = none ∧
    stage gapLog later third [after] old = some (.fixed (.regular after)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative.MixedBan.Tests
