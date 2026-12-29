import Dogma.OffsetLinkedAnswer
import Dogma.OffsetHistoryTests

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 46000

namespace Dogma.Offset.Register.Audit.Catalog.Linked.Tests
open Trial (a b c act received several lot debt sent)
open History.Tests (stage right)

def pass := right 3
def licensed := {c with term := .on ⟨6,0⟩, permittedEarly := true}
def lawOrDue (law : Bool) := if law then licensed else {c with term := .on (stage 3)}
def letter := act a pass 11 32
def next (t q : Nat) (u := licensed) := Maturity.Tests.sentAt (act u pass q 33) (stage t)
def missing := {lot pass with setting := none}
def scope (n : Nat) : Bar := {agreement := .unknown, onClaim := some (n,7)}
def free : World := (false,false)
def pact : World := (false,true)
def slot (x : Bool) : Choice := some (pass.b,x)
def openSize : Policy := {volume := .partialOpen}
def first := received letter 45 0
def again := received letter 46 1
def last := received (next 2 25) 47 2 133
def tape := [first,again,last]

def pair (n : Nat) : Source :=
  {several letter (next 2 25) with entries := [lot a,missing,lot licensed true],bar := scope n}

def linked (n : Nat) : Journal :=
  {src := pair n, tape := tape, date := stage 2, policy := openSize}

def accounts : List Name := [(201,7),(202,7),(203,7)]
def reports (j : Journal) (a : Choice) (ns := accounts) :=
  History.balances (source j a) j.policy j.social j.tape j.date ns

def events (j : Journal) (a : Choice) :=
  (run j a).map fun rs => rs.map fun row => (row.1,row.2.map fun z =>
    (z.1.failure,z.1.lines,z.2.map fun q => (q.1,q.2.map Detail.Report.obstacles)))

def unspent (x : World) : Report :=
  (x,some (none,[some (0,0,43),some (0,0,37),some (0,0,25)]))
def blocked : Report := (free,some (some (45,.recorded .unresolved),[none,none,none]))
def exhausted : Report := (pact,some (none,[some (0,0,43),some (0,25,12),some (0,25,0)]))
def one : Demand := ⟨some (202,7),[45],[(free,[45]),(pact,[])]⟩
def two : Demand := ⟨some (202,7),[45,47],[(free,[45]),(pact,[47])]⟩



theorem replay3502 :
    run (linked 202) none = .error (.earlyData [45,47]) ∧
    run (linked 201) none = .error (.earlyData [45,47]) ∧
    domain (linked 202) = .shared pass.b ∧ choices (linked 202) = [slot false,slot true] ∧
    History.worlds (pair 202) = [free,pact] ∧
    reports (linked 202) (slot false) = .ok [unspent free,unspent pact] ∧
    reports (linked 202) (slot true) = .ok [blocked,unspent pact] ∧
    reports (linked 201) (slot false) = .ok [unspent free,unspent pact] ∧
    reports (linked 201) (slot true) = .ok [blocked,exhausted] ∧
    ask (linked 202) = .ok (some one) ∧ ask (linked 201) = .ok (some two) ∧
    ask (linked 202) .positive = .ok (some one) ∧
    ask (linked 201) .positive = .ok (some two) := by
  repeat' first | apply And.intro | rfl

theorem bothActs (k : Nat) (x : Bool) :
    let s := source (linked k) (slot x)
    (query s.entries (202,7)).bind Entry.setting = some (clause pass.b x) ∧
    s.acts 32 = some (toggle letter x) ∧ s.acts 33 = some (toggle (next 2 25) x) ∧
    s.bar = scope k ∧ s.copies = (pair k).copies ∧ s.sheets = (pair k).sheets ∧
    (s.acts 32).map (fun f => f.d.notice.time) = some ⟨1,0⟩ ∧
    (s.acts 33).map (fun f => f.d.notice.time) = some (stage 2) := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def at47 (k : Nat) (ans : Choice) (x : World) :=
  History.past (source (linked k) ans) openSize .either x tape last

theorem reach :
    (at47 202 none free).failure = none ∧
    History.possible (pair 202) openSize .either free tape last
      ⟨33,(next 2 25).d.notice.what⟩ (next 2 25) = true ∧
    (at47 202 (slot true) free).failure = some (45,.recorded .unresolved) ∧
    (at47 202 (slot true) pact).failure = none ∧
    (at47 201 (slot true) free).failure = some (45,.recorded .unresolved) ∧
    (at47 201 (slot true) pact).failure = none ∧
    (at47 201 (slot true) pact).lines.map Line.action = [.stop 32,.duplicate] ∧
    strict (linked 202) (account (203,7)) = none ∧
    strict (linked 201) (account (203,7)) = none := by
  repeat' first | apply And.intro | rfl

theorem no47 :
    (∃ x ∈ History.worlds (pair 202), Depends (linked 202) pass.b .paired x first) ∧
    (∀ x ∈ History.worlds (pair 202), ¬ Depends (linked 202) pass.b .positive x last) ∧
    (∀ x ∈ History.worlds (pair 202), ¬ Depends (linked 202) pass.b .paired x last) ∧
    (∀ x ∈ History.worlds (pair 202), ¬ Depends (linked 202) pass.b .paired x again) := by
  have dom : domain (linked 202) = .shared pass.b := rfl
  have t : (linked 202).policy.law.view.early = .whenReceived := rfl
  have m : last ∈ slice (linked 202) := .tail _ (.tail _ (List.mem_cons_self ..))
  have u : again ∈ slice (linked 202) := .tail _ (List.mem_cons_self ..)
  refine ⟨⟨free,List.mem_cons_self ..,(affects_iff _ _ _ _ _ dom t (List.mem_cons_self ..)).mp rfl⟩,
    ?_,?_,?_⟩
  all_goals
    intro x hx
    change x ∈ [free,pact] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    all_goals
      first | rw [← affects_iff _ _ _ _ _ dom t m] | rw [← affects_iff _ _ _ _ _ dom t u]
      exact Bool.noConfusion

theorem onlyWithBan (x : World) (w : x ∈ History.worlds (pair 201)) :
    Depends (linked 201) pass.b .paired x last ↔ x = pact := by
  have h : last ∈ slice (linked 201) := .tail _ (.tail _ (List.mem_cons_self ..))
  rw [← affects_iff (linked 201) pass.b .paired x last rfl rfl h]
  change x ∈ [free,pact] at w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl
  · change false = true ↔ free = pact
    decide
  exact ⟨fun _ => rfl,fun _ => rfl⟩

def reject32 : Line := ⟨45,.stop 32,some .ineligible⟩
def copy32 : Line := ⟨46,.duplicate,none⟩
def net33 (n : Nat) : Line := ⟨47,.net 33 (serial c.b) (serial b.b) n,none⟩
def stop33 : Line := ⟨47,.stop 33,some .ineligible⟩

theorem kept :
    events (linked 202) (slot true) = .ok [
      (free,some (some (45,.recorded .unresolved),[],[(45,some [])])),
      (pact,some (none,[reject32,copy32,stop33],
        [(45,some [.veto]),(46,none),(47,some [.veto])]))] ∧
    events (linked 201) (slot true) = .ok [
      (free,some (some (45,.recorded .unresolved),[],[(45,some [])])),
      (pact,some (none,[reject32,copy32,net33 25],
        [(45,some [.veto]),(46,none),(47,some [])]))] := by
  exact ⟨rfl,rfl⟩



def fourth := debt 204 43 false
def prior31 (q : Nat) := act a fourth q 31
def fullFile (law : Bool) (q k : Nat) (t := 3) : Source :=
  let u := lawOrDue law
  let before := Trial.source (prior31 q) (prior31 q)
  let rest := several letter (next t 16 u)
  {rest with
    entries := [lot a,missing,lot u u.permittedEarly,lot fourth]
    bar := scope k
    acts := fun i => if i = 31 then before.acts i else rest.acts i
    copies := fun i => if i = 131 then before.copies 132 else rest.copies i
    sheets := fun i => if i = 131 then before.sheets 132 else rest.sheets i}

def e44 := received (prior31 43) 44 0 131
def e45 := received letter 45 1
def e46 := received letter 46 2
def e47 := received (next 3 16) 47 3 133
def four : List Event := [e44,e45,e46,e47]
def sample (law : Bool) (q := 43) (k := 201) : Journal :=
  {src := fullFile law q k, tape := four, date := stage 3}
def focus := posting 47 (203,7) (202,7)
def sixteen : Settlement := ⟨33,16,(0,16,9),(0,16,21)⟩
def fourNames := accounts ++ [(204,7)]
def paid31 : Report :=
  (free,some (none,[some (0,43,0),some (0,16,21),some (0,16,9),some (0,43,0)]))
def veto31 : Report :=
  (pact,some (none,[some (0,0,43),some (0,16,21),some (0,16,9),some (0,0,43)]))

theorem fourWays (law x : Bool) :
    reports (sample law) (slot x) fourNames = .ok [paid31,veto31] ∧
    (source (sample law) (slot x)).sheets = (sample law).src.sheets ∧
    (query (source (sample law) (slot x)).entries (203,7)).bind Entry.statute =
      (if law then some (c.b,Term.on ⟨6,0⟩) else none) ∧
    due (stage 3) (lawOrDue law).term = !law := by
  cases law <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem independent (law : Bool) :
    run (sample law) none = .error (.earlyData [45]) ∧
    ask (sample law) = .ok (some one) ∧
    strict (sample law) focus = some sixteen ∧
    strict (sample law) (record 47) = some (net33 16) ∧
    strict (sample law) (record 46) = some copy32 ∧
    strict (sample law) (record 45) = none ∧
    strict (sample law) (account (201,7)) = none := by
  cases law <;> repeat' first | apply And.intro | rfl



theorem established16 (law x ban : Bool) :
    let j := sample law
    ∃ ls y, Finished j (slot x) (false,ban) ls y ∧
      Established j (slot x) (false,ban) ⟨y,ls,none⟩ 47 (203,7) (202,7) sixteen := by
  have all := (settlement_iff _ _ _ _ _).mp (independent law).2.2.1
  have m : slot x ∈ choices (sample law) := by
    have cs : choices (sample law) = [slot false,slot true] := by cases law <;> rfl
    rw [cs]
    cases x
    · exact List.mem_cons_self ..
    exact List.Mem.tail _ (List.mem_cons_self ..)
  have w : (false,ban) ∈ History.worlds (sample law).src := by
    cases ban
    · exact List.mem_cons_self ..
    exact .tail _ (List.mem_cons_self ..)
  exact (all.2 _ m).2 _ w

def reasons (j : Journal) (a : Choice) :=
  (run j a).map fun rows => rows.map fun q => (q.1,q.2.map fun z => z.1.lines)

def track (veto : Bool) (why : Refusal) :=
  [if veto then (⟨44,.stop 31,some .ineligible⟩ : Line)
     else ⟨44,.net 31 (serial a.b) (serial fourth.b) 43,none⟩,
   ⟨45,.stop 32,some why⟩,copy32,net33 16]

theorem reasonChanges :
    reasons (sample true) (slot false) = .ok [
      (free,some (track false .ineligible)),(pact,some (track true .ineligible))] ∧
    reasons (sample true) (slot true) = .ok [
      (free,some (track false .exhausted)),(pact,some (track true .ineligible))] ∧
    strict (sample true) journal = none ∧
    strict (sample true) (explanation 46) = none ∧
    strict (sample true) (record 48) = none ∧
    strict (sample true) (account (205,7)) = none ∧
    strict (sample true) (posting 47 (201,7) (202,7)) = none := by
  repeat' first | apply And.intro | rfl

def paid := {sent b.b 22 43 0 with time := (⟨4,0⟩ : Moment)}
def short := {sample true with tape := paid :: four}

theorem attempt :
    strict (sample true 42) (record 47) = some (net33 16) ∧
    strict (sample true 42) (account (203,7)) = some (0,16,9) ∧
    strict (sample true 42) (account (202,7)) = none ∧
    strict (sample true 42) focus = none ∧
    reports (sample true 42) (slot true) fourNames = .ok [
      (free,some (none,[some (0,43,0),some (0,17,20),some (0,16,9),some (0,42,1)])),veto31] ∧
    strict (sample true 43 204) focus = none ∧
    strict short focus = some ⟨33,15,(0,15,10),(22,15,0)⟩ := by
  repeat' first | apply And.intro | rfl

def shift (law sentAt : Bool) : Journal :=
  {sample law with
    src := fullFile law 43 201 2
    policy := if sentAt then Trial.dispatch else {}}

def late : Demand := ⟨some (202,7),[47],[(free,[47]),(pact,[47])]⟩
def neither : Demand := ⟨none,[],[(free,[]),(pact,[])]⟩

theorem moments :
    ask (shift true false) = .ok (some one) ∧
    strict (shift true false) focus = some sixteen ∧
    ask (shift true true) = .ok (some late) ∧
    strict (shift true true) focus = none ∧
    ask (shift false true) = .ok (some neither) ∧
    strict (shift false true) (record 47) = some stop33 ∧
    strict {sample true with date := stage 2} focus = none ∧
    strict {sample true with date := stage 2} (account (202,7)) = some (0,0,37) ∧
    ask {linked 202 with date := stage 4} = .ok (some one) ∧
    ask {linked 202 with tape := [first,again,{last with time := stage 3}]} =
      .ok (some one) := by
  repeat' first | apply And.intro | rfl

def stranger := {first with what := Row.delivery 132 99}
def barred : Journal :=
  {linked 202 with src := {pair 202 with bar := {scope 202 with agreement := .yes}}}
def closed : Journal :=
  {linked 202 with src := {pair 202 with bar := {scope 202 with agreement := .conflict}}}
def serialCases := {linked 202 with policy := ({} : Policy)}
def lost := {linked 202 with tape := [stranger,again,last]}

theorem challenge :
    ask lost = .ok (some ⟨some (202,7),[46],[(free,[46]),(pact,[])]⟩) ∧
    ask barred = .ok (some ⟨none,[],[(pact,[])]⟩) ∧
    strict barred (account (202,7)) = some (0,0,37) ∧
    strict barred (explanation 47) = none ∧
    ask closed = .error (.hearing .assumptions) ∧ strict closed (record 45) = none ∧
    ask serialCases = .ok (some ⟨some (202,7),[45,47],[(free,[45,47]),(pact,[])]⟩) ∧
    reports serialCases (slot true) = .ok [
      (free,some (none,[some (0,11,32),some (0,36,1),some (0,25,0)])),unspent pact] := by
  repeat' first | apply And.intro | rfl

def badDoc : Journal :=
  let papers := several (act a pass 12 32) (next 1 25)
  {linked 202 with src := {pair 202 with sheets := papers.sheets}}

def mistakes : Fault := .paper [(45,.wrongText 132),(46,.wrongText 132),(47,.wrongTime 133)]
def absent := {last with what := Row.delivery 144 2}
def alien := {linked 202 with tape := [first,again,absent]}
def reordered := {badDoc with tape := [again,first,last]}
def twice := {linked 202 with src := {pair 202 with entries := missing :: (pair 202).entries}}
def falseLicence := {linked 202 with src :=
  {pair 202 with entries := [lot a,missing,{lot licensed true with statute := some (a.b,licensed.term)}]}}

theorem documents :
    ask badDoc = .error mistakes ∧
    review badDoc = [(slot false,.error mistakes),(slot true,.error mistakes)] ∧
    strict badDoc (record 45) = none ∧
    ask reordered = .error .order ∧ ask twice = .error .duplicateName ∧
    ask alien = .error (.paper [(47,.absent 144)]) ∧
    ask {alien with date := stage 1} = .ok (some one) ∧
    ask {linked 202 with tape := [first,{again with time := first.time},last]} = .error .order ∧
    ask falseLicence = .error (.hearing (.statements [(47,.active)])) ∧
    strict falseLicence (record 45) = none := by
  repeat' first | apply And.intro | rfl

def from99 := {letter with d := changeNotice letter.d {letter.d.notice.what with fromParty := 99}}
def wrong : Journal :=
  {src := {Trial.source from99 from99 with entries := [lot a,missing]},
   tape := [e45], date := stage 3}
def badReason := [(45,some [Detail.Fault.fromParty,.passiveNotDue])]

theorem unsupportedReason :
    events wrong none = .ok [(free,some (none,[reject32],badReason))] ∧
    events wrong (slot false) = .ok [(free,some (none,[reject32],badReason))] ∧
    events wrong (slot true) = .ok [(free,some (none,[reject32],[(45,some [.fromParty])]))] ∧
    ask wrong = .ok (some ⟨none,[],[(free,[])]⟩) ∧
    strict wrong (record 45) = some reject32 ∧
    strict wrong (explanation 45) = none := by
  repeat' first | apply And.intro | rfl

def unsupported := {linked 202 with src := {pair 202 with entries := [lot a,lot licensed true]}}
def asserted := {linked 202 with src :=
  {pair 202 with acts := (several (toggle letter true) (next 2 25)).acts}}
def otherGap := {sample true with src :=
  {fullFile true 43 201 with entries := [lot a,missing,lot licensed true,{lot fourth with setting := none}]}}
def inFuture : Journal :=
  {src := {pair 202 with entries := [{lot a with born := stage 2}]},tape := [], date := stage 1}
def known (x : Bool) := {linked 202 with src := fill (pair 202) pass.b x}

theorem absentEvidence :
    domain unsupported = .outside ∧ choices unsupported = [] ∧
    strict unsupported (account (201,7)) = none ∧
    domain asserted = .outside ∧ strict asserted (record 45) = none ∧
    domain otherGap = .outside ∧ strict otherGap focus = none ∧
    strict inFuture (account (201,7)) = none ∧
    strict inFuture (account (202,7)) = none ∧ strict inFuture (record 45) = none ∧
    strict (known false) (account (202,7)) = some (0,0,37) ∧
    strict (known true) (account (202,7)) = none := by
  repeat' first | apply And.intro | rfl

theorem closedInput (x : Bool) :
    review (known x) = [(none,History.review (known x).src openSize .either tape (stage 2))] := by
  exact bridge (known x) (by cases x <;> rfl)

theorem motives :
    strict wrong (obstacle 45 .fromParty) = some true ∧
    strict wrong (obstacle 45 .passiveNotDue) = none ∧
    strict (sample true) (obstacle 46 .veto) = none ∧
    strict (sample true) (obstacle 47 .veto) = some false ∧
    (study (sample true) focus).confirmed = some sixteen ∧
    (study (sample true) focus).requests = .ok (some one) ∧
    (study (sample true) focus).initial = .error (.earlyData [45]) := by
  repeat' first | apply And.intro | rfl

def allows47 (k : Nat) (x : World) :=
  let s := source (linked k) (slot true)
  History.possible s openSize .either x tape last
    ⟨33,(next 2 25).d.notice.what⟩ (toggle (next 2 25) true)

theorem actual47 (x : World) (w : x ∈ History.worlds (pair 202)) :
    allows47 202 x = false ∧ (allows47 201 x = true ↔ x = pact) := by
  change x ∈ [free,pact] at w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl
  · refine ⟨rfl,?_⟩
    change false = true ↔ free = pact
    decide
  exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩




def spendC := act c pass 25 31
def spendRest := act c fourth 11 32
def oneSide : Journal :=
  let s := Trial.source spendC spendC
  let t := several spendRest (next 2 25 a)
  let all := {t with
    entries := [lot a,missing,lot c,lot fourth]
    acts := fun i => if i = 31 then s.acts i else t.acts i
    copies := fun i => if i = 131 then s.copies 132 else t.copies i
    sheets := fun i => if i = 131 then s.sheets 132 else t.sheets i}
  {src := all, policy := openSize, date := stage 2,
   tape := [received spendC 44 0 131,received spendRest 45 1,last]}

theorem differentReach :
    reports oneSide (slot false) = .ok [blocked] ∧
    reports oneSide (slot true) = .ok [
      (free,some (none,[some (0,12,31),some (0,37,0),some (0,25,0)]))] ∧
    ask oneSide .positive = .ok (some ⟨some (202,7),[44,47],[(free,[44,47])]⟩) ∧
    ask oneSide .paired = .ok (some ⟨some (202,7),[44],[(free,[44])]⟩) ∧
    strict oneSide (account (202,7)) = none := by
  repeat' first | apply And.intro | rfl

theorem reported47 :
    ∀ t : Bool, InLog (linked 201) (slot t) pact last := by
  have m : 47 ∈ two.deliveries := List.Mem.tail _ (List.mem_cons_self ..)
  obtain ⟨e,em,h,x,w,same,logs⟩ :=
    pairedHistories (linked 201) pass.b two 47 rfl rfl m
  have ord : Trace.Admissible (slice (linked 201)) :=
    (Trace.ordered_iff ..).mp rfl
  have here : last ∈ slice (linked 201) := .tail _ (.tail _ (List.mem_cons_self ..))
  have eq := Trace.unique_id ord em here h
  subst e
  have xeq := (onlyWithBan x w).mp same
  subst x
  exact logs

end Dogma.Offset.Register.Audit.Catalog.Linked.Tests
