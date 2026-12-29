import FixReturn
set_option autoImplicit false
namespace Revision.DerivedReturn.Tests
open Life Life.Ledger Mixed



def docs (s : Option Path) : Evidence :=
  { facts := ⟨fun _ => some ⟨4,4,{refund := some true}⟩,
              fun _ _ => some ⟨4,4,⟨some 4,some true⟩⟩⟩
    awareness := fun _ => some ⟨4,4,⟨some false,some false⟩⟩
    select := fun i p => if i == 4 && p == .excess then s else none }

def pair (n : Nat) (s : Option Path := some .repeatRegress) : Input :=
  ⟨Compare.D.pairZ n n n n,docs s,{}⟩

def extend (i : Input) (events : List Event) (rs : List Model.Recourse) : Input :=
  let u := i.story
  {i with story := {u with raw := {u.raw with events := u.raw.events ++ events}
                           rules := {u.rules with reimbursements := u.rules.reimbursements ++ rs}}}

def throughDay (i : Input) (day : Nat) : Input :=
  {i with story := {i.story with raw := {i.story.raw with asOf := day},through := some day}}

def posted (n paid : Nat) (ord := 5) (day := 4) (s : Option Path := some .repeatRegress) :=
  extend (pair n s) [⟨5,7,day,ord,.paid 2 4 2 paid⟩] [⟨5,4,.repeatRegress⟩]

def unitRun := posted 1 1
def back : Payout := ⟨6,7,4,6,4,5,1,2,1⟩
def more (ids : List Nat) :=
  extend unitRun [VChecks.e 6 4 (.paid 1 2 2 1)] (ids.map fun j => ⟨6,j,.refund⟩)

def legacy (ids : List Nat) :=
  (Revision.evaluate (more ids)).map fun a => a.principal.book.remaining
def ff16 := (Revision.evaluate unitRun).map fun a => a.followUp 4
def left (i : Input) (rs : List Payout) :=
  (DerivedReturn.evaluate i rs).map fun z => z.primary.principal.book.remaining
def view (i : Input) (rs : List Payout) (j := 4) :=
  (DerivedReturn.evaluate i rs).map fun z =>
    let b := z.balance j
    (z.primary.principal.book.remaining, b.toSurety.map Event.id, received b.toSurety,
     b.dueToSurety, b.toDebtor.map Payout.id, b.returned, b.dueToDebtor)

def sameDay := posted 1 1 8
def closeSameDay := {back with order := 9}
def filing : Filing := ⟨4,4,5,4,2,1⟩
def toSurety := extend (pair 1 (some .refund)) [VChecks.e 5 4 (.paid 1 4 2 1)] [⟨5,4,.refund⟩]
def splitRun := extend (posted 2 1) [VChecks.e 8 4 (.paid 2 4 2 1)] [⟨8,4,.repeatRegress⟩]
def part1 := {back with order := 9, settledBy := 8}
def part2 := {part1 with id := 42, order := 10}
def twice := {back with id := 7, order := 7}
def tomorrow := {back with day := 5, order := 0}


def twinInput : Input :=
  ⟨VChecks.inp [VChecks.op,Compare.D.policy 2,VChecks.e 3 3 (.paid 2 1 2 2),
     VChecks.e 4 4 (.paid 4 1 2 1),VChecks.e 6 4 (.paid 4 1 2 1),
     VChecks.e 7 4 (.paid 2 4 2 1),VChecks.e 9 4 (.paid 2 4 2 1)]
    4 {Compare.D.pRules with reimbursements := [⟨7,4,.repeatRegress⟩,⟨9,6,.repeatRegress⟩]}
    (Compare.D.terms 2), docs none,{}⟩
def t1 : Payout := ⟨8,7,4,8,4,7,1,2,1⟩
def t2 : Payout := ⟨10,7,4,10,6,9,1,2,1⟩
def mixedPaths : Input :=
  let s := twinInput.story
  {twinInput with story := {s with
    raw := {s.raw with events := s.raw.events.map fun e =>
      if e.id = 9 then {e with fact := .paid 1 4 2 1} else e}
    rules := {s.rules with reimbursements := [⟨7,4,.repeatRegress⟩,⟨9,6,.refund⟩]}}}


def unresolved : Input :=
  ⟨VChecks.inp [VChecks.op,Compare.D.policy 1,VChecks.e 3 2 (.agreed .originalAndIncoming false false),
    VChecks.e 4 2 (.coverageConsent 2 3 3),VChecks.e 5 3 .creditorConsent,
    VChecks.e 6 4 (.paid 3 1 3 1),VChecks.e 7 4 (.paid 4 1 3 1),VChecks.e 8 4 (.paid 3 4 3 1)]
    4 {VChecks.p with reimbursements := [⟨8,7,.repeatRegress⟩]} (Compare.D.terms 1),
    docs none,{}⟩


def incoming : Input :=
  ⟨VChecks.inp [VChecks.op,Compare.D.policy 1,VChecks.e 3 2 (.agreed .creditorAndIncoming false false),
    VChecks.e 4 2 (.noticeSent 3 4),VChecks.e 5 2 (.noticeReceived 4),
    VChecks.e 11 3 (.coverageDeadline 2 4 5),VChecks.e 12 3 (.coverageConsent 2 3 3),
    VChecks.e 6 4 (.paid 3 1 3 1),VChecks.e 7 4 (.paid 4 1 3 1),VChecks.e 8 4 (.paid 3 4 3 1)]
    4 {VChecks.p with reimbursements := [⟨8,7,.repeatRegress⟩]} (Compare.D.terms 1),
    docs none,{}⟩
def toIncoming : Payout := ⟨9,7,4,9,7,8,1,3,1⟩



def combination (reuse := false) : Input :=
  let ev := fun n f => VChecks.e n 4 f
  let rules := {VChecks.p with
    offsetBy := .counterparty
    reimbursements := [⟨8,5,.suretyRight⟩,⟨9,7,.repeatRegress⟩]}
  let stream := VChecks.inp [VChecks.op,Compare.D.policy 3,
    ev 3 (.offsetApplied 2 1),ev 4 (.offsetApplied 2 1),ev 5 (.paid 4 1 2 1),
    ev 6 (.paid 2 1 2 2),ev 7 (.paid 4 1 2 2),ev 8 (.paid 2 4 2 1),ev 9 (.paid 2 4 2 2)]
    4 rules (Compare.D.terms 5)
  let d := docs none
  let evidence := {d with
    facts := {d.facts with grounds := fun _ => some ⟨1,0,{surety := some true,refund := some true}⟩}
    select := fun k p => if k == 5 && p == .credited then some .suretyRight
                         else if k == 7 && p == .excess then some .repeatRegress else none}
  let doc : B.Statement := ⟨18,2,1,some ⟨1,0⟩,⟨1,0⟩,some true,some true,some true,some true,some true⟩
  let offsets : Notice.File :=
    {titles := fun j => if j = 18 then some ⟨2,2,⟨1,0⟩⟩ else none
     statements := fun k => if k = 8 ∨ k = 9 then some doc else none
     ref := fun e => if e = 3 then some 8 else if e = 4 then some (if reuse then 8 else 9) else none}
  ⟨stream,evidence,offsets⟩

def finish : Payout := ⟨10,7,4,10,7,9,1,2,2⟩
def combined (reuse := false) := (DerivedReturn.evaluate (combination reuse) [finish]).map fun z =>
  (z.history.map Event.id,z.primary.principal.book.ids,z.primary.principal.book.cash,
   z.primary.principal.book.offset,z.primary.principal.book.remaining,
   z.primary.review 5 .suretyRight,z.primary.review 7 .repeatRegress,
   (z.balance 7).returned,(z.balance 7).dueToDebtor)

end Revision.DerivedReturn.Tests
