import Dogma.GuaranteeDeskNotice
import Dogma.GuaranteeDiscoveryTests
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
namespace Dogma.Guarantee.Desk.Trial
open Call (act amended filed extra sheet prescribed explanation)
open Review (old)
open Pause (Reason)
open Pause.Scrutiny.Trial (home wrong)
def book (f : Pause.Maturity.File) : Case :=
  {file:={f with paid:=[]},cut:=⟨44,1⟩,closed:=.yes,calendar:={},span:=.different,close:=9}
def courier (b : Bool) :=
  book {Pause.Maturity.Trial.byPost with request:={amended with
    main:={amended.main with channel:=.courier 4,dispatchCounts:=b}}}
def arrival := {courier false with file:={(courier false).file with copy:=Pause.Maturity.Trial.onArrival.copy}}
theorem dispatch :
    Pause.Scrutiny.reasons (courier false).file=some [] ∧
    answer (courier false) .late=none ∧ pending (courier false)=[.late] ∧
    defects (courier false)=[] ∧ clean (courier false)=false ∧
    clean (courier true)=true ∧ defects arrival=[.late] ∧
    refuse arrival .command=true ∧ refuse arrival .power=false := by
  repeat' first | apply And.intro | rfl

def taskFile := {book home with file:={home with stamps:=[]},closed:=.unknown,cut:=⟨11,1⟩}
theorem beforeInspection :
    queue {taskFile with cut:=⟨11,0⟩}=[] ∧
    queue taskFile=[⟨3,5,8,⟨11,1⟩,.compare⟩,⟨3,5,8,⟨11,1⟩,.examine⟩] ∧
    clean taskFile=false ∧ defects taskFile=[] ∧
    defects (book {home with request:={amended with form:=.oral}})=[.request] ∧
    defects (book {home with linked:=12})=[.request] ∧
    defects (book {home with request:={amended with main:={amended.main with fromParty:=2}}})=[.request] ∧
    defects (book {home with request:={amended with requested:=101}})=[.request] := by
  repeat' first | apply And.intro | rfl

def single (slot : Nat) :=
  book {home with request:=Call.attach act,stamps:=[{old with slot:=slot}]}
def double (i : Nat) (ok : Bool) :=
  book {home with request:={Call.file with main:={sheet with annexes:=[act,act]}},stamps:=[old,{old with slot:=i,contents:=ok}]}
theorem positions :
    clean (single 0)=true ∧ Pause.Scrutiny.reasons (single 1).file=some [] ∧
    pending (single 1)=[.annex] ∧ defects (single 1)=[] ∧
    clean (double 1 true)=true ∧
    defects (book {home with request:={amended with main:={sheet with annexes:=[act,act]}},stamps:=[old,{old with slot:=1}]})=[.request] ∧ defects (double 1 false)=[.annex] ∧
    pending (double 0 true)=[.annex] ∧ defects (double 0 true)=[] ∧
    clean (changeTruth (double 1 true) (fun _ => some false))=true := by
  repeat' first | apply And.intro | rfl

def withheld := {arrival with file:={arrival.file with request:={arrival.file.request with
  main:={arrival.file.request.main with annexes:=[{act with conforms:=none},explanation]}}}}
theorem mixed :
    defects withheld=[.late] ∧ pending withheld=[.annex] ∧ refuse withheld .command=true ∧
    defects {withheld with closed:=.unknown}=[.late] := by
  repeat' first | apply And.intro | rfl

def linkedRule : Call.Rule := {prescribed with supplements:=.linked}
def later (belongs : Bool) :=
  book {home with copy:=Pause.Maturity.Trial.sent linkedRule 20,stamps:=[old],request:=Call.filed 0 1 {Call.extra with annexes:=[act],accompaniesRequest:=some belongs}}
def annex (ks : List Key) :=
  book {home with copy:=Pause.Maturity.Trial.sent linkedRule 20,request:=Call.filed 1 0 {Call.extra with annexes:=[{explanation with stated:=ks}],accompaniesRequest:=some true}}
theorem attached :
    clean (later true)=true ∧ writtenSet (later true)=true ∧
    writtenSet (later false)=false ∧ defects (later false)=[.annex] ∧
    defects (annex [])=[.request] ∧ clean (annex [14])=true ∧
    bound (annex [])=some ⟨19,9⟩ ∧ bound (later false)=some ⟨16,9⟩ := by
  repeat' first | apply And.intro | rfl

def rejected : Refusal := ⟨5,8,3,1,⟨12,1⟩,.annex⟩
def letter (d k : Nat) : Message := ⟨⟨5,8,3,1,true,none,⟨d,k⟩,false⟩,.annex⟩
def copyDays (n : Nat) := {book wrong with days:=some n}
def agreed (n : Nat) :=
  let x := copyDays n
  {x with file:={x.file with copy:={x.file.copy with signed:=[Issuance.sealed (paper x)]}}}
theorem noticeTime :
    required (book wrong) .annex=some ⟨5,8,3,1,⟨16,9⟩,.annex⟩ ∧
    supported (book wrong) rejected=true ∧
    notice (book wrong) rejected=some ⟨5,8,3,1,⟨16,9⟩,.annex⟩ ∧
    performed (book wrong) rejected []=false ∧
    good (book wrong) rejected (letter 16 9)=true ∧ good (book wrong) rejected (letter 16 10)=false ∧
    good (book wrong) rejected (letter 12 0)=false ∧
    good (book wrong) rejected {letter 16 9 with basis:=.request}=false ∧
    good (book wrong) rejected {letter 16 9 with letter:={(letter 16 9).letter with toParty:=2}}=false ∧
    good (book wrong) rejected {letter 16 9 with letter:={(letter 16 9).letter with stated:=false}}=false ∧
    supported (book home) rejected=false ∧ notice (book home) rejected≠none := by
  repeat' first | apply And.intro | rfl | decide

theorem sameDocument :
    entry (copyDays 6)=false ∧ notice (copyDays 6) rejected=none ∧
    good (book wrong) rejected (letter 17 1)=false ∧
    good (agreed 6) rejected (letter 17 1)=true ∧
    good (agreed 30) rejected (letter 41 9)=true ∧
    good (agreed 31) rejected (letter 42 9)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Desk.Trial
