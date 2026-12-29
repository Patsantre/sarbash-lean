import Dogma.AstreinteCut
import Dogma.AstreinteExecutionTests
set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace Dogma.Redress.Nature.Choice.Act.Cut.Tests
open Preserve (Matter)
open Preserve.Tests (loss fee pay)
open Execution.Tests (task done handed)
open Act.Tests (bank)
open Trials (reading)

def labor := Execution.Tests.work
def w : Reading := ⟨reading,.principles,true⟩
def now := Moment.mk 11 1
def filingDate := Moment.mk 7 3
def until16 := closing labor (some ⟨16,4⟩)
def cashFor (r : Record) (xs : Cash := []) (t := now) (k := Breach.missing) : Matter :=
  let m := Preserve.Tests.facts k xs
  {m with i := {m.i with debt := r.x.case.suit.obligation}, t := t}
def ordinary := Preserve.ordinary loss .yes
def money (n : Nat) :=
  let r := task (.money 1) false
  replaceSuit r (Trials.claim {Cases.part with object := .money 1,units := n})
def loan := money 7
def principal : Entry := ⟨41,4,⟨9,1⟩,⟨7,2,3,.money 1,7⟩⟩
def paid (r : Record) (e : Entry := principal) : Record :=
  {r with delivered := some ⟨e,.voluntary⟩}
def confirm (m : Matter) (e : Entry := principal) : Matter := {m with given := some e}
def paidLoan := paid loan
def service := task (.service 71) false
def performed := {service with delivered := some (handed .voluntary (.service 71))}
def before (r : Record) (xs : Cash := []) := cashFor r xs
def check (r : Record) (xs : Cash := []) (t := now) := run w (cashFor r xs t) r
def waitingFor (n : Nat) : Option (State × Account) := some ((true,true,none,n),⟨0,n,0⟩)
def ended (n : Nat) (mode : Option ModeOfReceipt := none) : Option (State × Account) :=
  some ((true,false,mode,n),⟨0,n,0⟩)


theorem previous :
    allowed reading .principles until16.x 11=true ∧ finalAt until16 now=true ∧
    openAt until16 now=true ∧ Execution.examine reading .principles until16 now=none ∧
    Execution.jointly reading .principles ordinary (before labor) until16=[] ∧
    Preserve.order (before labor) until16.x.case.suit filingDate=false ∧
    Execution.jointly reading .principles ordinary (before loan [principal]) loan=
      [(⟨0,22,0⟩,some 7)] ∧
    Execution.jointly reading .principles ordinary (confirm (before loan)) paidLoan=
      [(⟨0,0,0⟩,some 7)] ∧
    Execution.jointly reading .principles ordinary (confirm (before loan [principal])) paidLoan=[] := by
  repeat' first | apply And.intro | rfl

theorem timeline :
    examine w until16 now=some (true,true,none,22) ∧
    order (before labor) until16.x.case.suit filingDate=true ∧
    filed w (before labor) until16.x.case.suit filingDate=true ∧
    jointly w ordinary (before labor) until16=[(⟨0,22,0⟩,some 7)] ∧
    check until16 [] ⟨8,3⟩=some ((false,false,none,0),⟨0,0,0⟩) ∧
    check until16 [] ⟨8,4⟩=waitingFor 0 ∧
    check until16 [] now=waitingFor 22 ∧
    check until16 [] ⟨16,3⟩=waitingFor 77 ∧
    check until16 [] ⟨16,4⟩=ended 77 ∧
    check until16 [] ⟨30,5⟩=ended 77 ∧
    check (closing labor (some ⟨8,0⟩))=none ∧
    check (closing labor (some ⟨8,1⟩))=ended 0 ∧
    check (closing labor (some ⟨8,1⟩)) [] ⟨8,1⟩=some ((false,false,none,0),⟨0,0,0⟩) ∧
    check {until16 with award := 0}=waitingFor 0 ∧
    check {until16 with award := 0} [] ⟨16,4⟩=ended 0 := by
  repeat' first | apply And.intro | rfl

def completed (r : Record) (t : Moment) :=
  replaceSuit r {r.x.case.suit with completed := some t}
def onceAt (r : Record) :=
  {r with x := {r.x with case := {r.x.case with scale := .single}}}

theorem edges :
    check (completed labor ⟨11,2⟩)=waitingFor 22 ∧
    check (completed labor ⟨11,1⟩)=ended 22 ∧
    check (completed labor ⟨10,4⟩)=ended 11 ∧
    check (completed done ⟨10,4⟩)=ended 11 (some .voluntary) ∧
    check (completed done ⟨10,3⟩)=none ∧
    check (closing done (some ⟨9,4⟩))=ended 0 ∧
    check (closing done (some ⟨10,4⟩))=ended 11 (some .voluntary) ∧
    check (closing done (some ⟨11,0⟩))=ended 11 (some .voluntary) ∧
    check (closing (onceAt labor) (some ⟨9,0⟩))=ended 0 ∧
    check (closing (onceAt labor) (some ⟨9,1⟩))=ended 11 ∧
    check (onceAt paidLoan)=ended 11 (some .voluntary) ∧
    check (onceAt loan) [{principal with time := ⟨9,0⟩}]=ended 0 (some .voluntary) ∧
    check (closing labor (some ⟨10,0⟩))=ended 11 ∧
    check (closing labor (some ⟨9,99⟩))=ended 0 := by
  repeat' first | apply And.intro | rfl

theorem channels :
    check loan=waitingFor 22 ∧ check loan [principal]=ended 0 (some .voluntary) ∧
    check paidLoan=ended 0 (some .voluntary) ∧ check paidLoan [principal]=check loan [principal] ∧
    run w (confirm (before loan)) loan=check loan [principal] ∧
    run w (confirm (before loan [principal])) paidLoan=check loan [principal] ∧
    check loan [principal] ⟨9,0⟩=waitingFor 0 ∧
    check loan [principal] ⟨9,1⟩=ended 0 (some .voluntary) ∧
    check (money 1) [{principal with what := {principal.what with units := 1}}]=ended 0 (some .voluntary) ∧
    damages w (before loan [principal,pay]) loan loss .yes=[(⟨0,0,0⟩,some 5)] ∧
    damages w (confirm (before loan [principal,pay])) paidLoan loss .yes=[(⟨0,0,0⟩,some 5)] ∧
    damages w (before loan [pay]) paidLoan loss .yes=[(⟨0,0,0⟩,some 5)] := by
  repeat' first | apply And.intro | rfl

def wrong := {principal with what := {principal.what with recipient := 6}}
def foreignDebt := {principal with what := {principal.what with forKey := 44}}
def later := {principal with time := ⟨11,2⟩}
def small := {principal with what := {principal.what with units := 3}}
def repeated := {pay with uid := principal.uid}
def bad := {wrong with time := ⟨16,3⟩}
def contradiction := {fee with time := ⟨13,3⟩}



theorem reject :
    check loan [wrong]=waitingFor 22 ∧ check loan [foreignDebt]=waitingFor 22 ∧
    check loan [{principal with deal := 5}]=waitingFor 22 ∧
    check loan [{principal with what := {principal.what with giver := 99}}]=waitingFor 22 ∧
    check loan [{principal with what := {principal.what with object := .money 2}}]=waitingFor 22 ∧
    check (paid loan wrong)=none ∧ check (paid loan foreignDebt)=none ∧
    check loan [principal,principal]=none ∧ check loan [principal,repeated]=none ∧
    check paidLoan [repeated]=none ∧ check paidLoan [{pay with time := principal.time}]=none ∧
    check loan [{principal with uid := 22}]=none ∧ check loan [{pay with uid := 22}]=none ∧
    check loan [small]=none ∧ check loan [small,{principal with uid := 43,time := ⟨9,2⟩}]=none ∧
    check loan [principal,{principal with uid := 43,time := ⟨9,2⟩}]=none ∧
    check paidLoan [{principal with uid := 42}]=none ∧
    run w (confirm (before loan [principal]) wrong) paidLoan=none ∧
    check {loan with delivered := some ⟨principal,.enforced⟩} [principal]=none ∧
    check loan [{principal with time := ⟨8,0⟩}]=none ∧
    check loan [{principal with time := ⟨7,3⟩}]=none ∧
    check loan [{principal with what := {principal.what with units := 0}}]=none := by
  repeat' first | apply And.intro | rfl

theorem futureConflict :
    check loan [later]=waitingFor 22 ∧ check loan [later] ⟨11,2⟩=ended 22 (some .voluntary) ∧
    check loan [later,pay]=waitingFor 22 ∧ check loan [later,pay] ⟨11,2⟩=none ∧
    check loan [fee,contradiction]=some ((true,true,none,22),⟨11,11,0⟩) ∧
    check loan [fee,contradiction] ⟨13,3⟩=none ∧
    check (paid loan bad) [principal]=ended 0 (some .voluntary) ∧
    check (paid loan bad) [principal] ⟨16,3⟩=none ∧
    run w (confirm (before loan [principal]) bad) paidLoan=ended 0 (some .voluntary) ∧
    check (paid labor bad)=waitingFor 22 ∧ check (paid service bad)=waitingFor 22 ∧
    check {labor with effective := some ⟨13,2⟩}=some ((false,false,none,0),⟨0,0,0⟩) ∧
    check {labor with effective := some ⟨13,2⟩} [] ⟨13,2⟩=none := by
  repeat' first | apply And.intro | rfl

def closes := closing labor (some ⟨10,4⟩)
def tailFee := bank 59 11 1 11
def laterLoan := {principal with time := ⟨10,4⟩}

theorem measures :
    check loan [fee,pay]=some ((true,true,none,22),⟨11,11,0⟩) ∧
    check loan [principal,fee]=none ∧ check loan [fee,laterLoan]=some ((true,false,some .voluntary,11),⟨11,0,0⟩) ∧
    check loan [laterLoan,tailFee]=some ((true,false,some .voluntary,11),⟨11,0,0⟩) ∧
    check closes [tailFee]=some ((true,false,none,11),⟨11,0,0⟩) ∧
    check closes [bank 45 11 0 12]=none ∧
    check closes [bank 45 9 4 1]=none ∧
    check closes [bank 45 10 1 4,bank 46 11 0 7]=some ((true,false,none,11),⟨11,0,0⟩) ∧
    check closes [bank 45 10 1 4,bank 46 11 0 8]=none ∧
    check closes [bank 45 10 1 7 5]=ended 11 ∧
    check closes [{fee with what := {fee.what with object := .money 2}}]=ended 11 ∧
    damages w (before labor [tailFee,pay]) closes loss .yes=[] ∧
    damages w (before labor [pay,tailFee]) closes loss .yes=[(⟨11,0,0⟩,some 5)] ∧
    damages w (before labor [pay,tailFee]) closes loss .no=[(⟨11,0,0⟩,none)] ∧
    damages w (before labor [pay,tailFee]) closes loss .unknown=
      [(⟨11,0,0⟩,none),(⟨11,0,0⟩,some 5)] ∧
    damages w (before labor []) closes {loss with id := 22} .yes=[] ∧
    damages w (before labor []) closes {loss with id := 7} .yes=[] := by
  repeat' first | apply And.intro | rfl

theorem positiveActs :
    check labor [principal]=waitingFor 22 ∧ check service [principal]=waitingFor 22 ∧
    check (paid labor)=none ∧ check (paid service)=none ∧
    check done [] ⟨10,3⟩=waitingFor 11 ∧ check done [] ⟨10,4⟩=ended 11 (some .voluntary) ∧
    check performed [] ⟨10,3⟩=waitingFor 11 ∧
    check performed [] ⟨10,4⟩=ended 11 (some .voluntary) ∧
    check {labor with delivered := performed.delivered}=none ∧
    check {service with delivered := done.delivered}=none ∧
    check {labor with delivered := some (handed .enforced (.work 51))}=none ∧
    check {service with delivered := some (handed .enforced (.service 71))}=none ∧
    check (Act.Tests.takeAt 10 4 .enforced)=ended 11 (some .enforced) ∧
    check {Act.Tests.takeAt 10 4 .enforced with forceAfter := some ⟨10,4⟩}=none ∧
    damages w (cashFor labor [fee,pay] now .defective) done loss .yes=[(⟨11,0,0⟩,some 5)] ∧
    damages w (cashFor service [fee,pay] now .defective) performed loss .yes=[(⟨11,0,0⟩,some 5)] ∧
    damages w (cashFor loan [fee,pay,laterLoan] now .defective) loan loss .yes=
      [(⟨11,0,0⟩,some 5)] := by
  repeat' first | apply And.intro | rfl

def withoutMotion (r : Record) := {r with x := {r.x with case := {r.x.case with motion := none}}}
def askAt (r : Record) (t : Moment) := filed w (before r) r.x.case.suit t
def stopAt (u : Moment) := closing labor (some u)
def filingFor (r : Record) (s : Stage) := join w ordinary (before r) r s

theorem filingOnly :
    askAt until16 filingDate=true ∧ askAt (stopAt ⟨7,4⟩) filingDate=true ∧
    askAt (stopAt ⟨7,3⟩) filingDate=false ∧ askAt (stopAt ⟨7,2⟩) filingDate=false ∧
    askAt (completed labor filingDate) filingDate=false ∧
    filed w (before loan [principal]) loan.x.case.suit ⟨9,0⟩=true ∧
    filed w (before loan [principal]) loan.x.case.suit ⟨9,1⟩=false ∧
    filingFor until16 .ordinary=[(.ordinary,some 7)] ∧
    filingFor until16 (.filed filingDate)=[(.filed,some 7)] ∧
    filingFor until16 .decided=[(.decided ⟨0,22,0⟩,some 7)] ∧
    filingFor (stopAt ⟨7,4⟩) (.filed filingDate)=[(.filed,some 7)] ∧
    filingFor (stopAt ⟨7,4⟩) .decided=[] ∧
    filingFor (withoutMotion service) (.filed filingDate)=[(.filed,some 7)] ∧
    filingFor (withoutMotion service) .decided=[] ∧
    check {withoutMotion service with award := 0}=waitingFor 0 ∧
    check {withoutMotion loan with award := 0}=waitingFor 0 ∧
    check {loan with effective := none}=some ((false,false,none,0),⟨0,0,0⟩) ∧
    check loan [] filingDate=none ∧
    check {loan with x := {loan.x with case := {loan.x.case with inKind := false}}}=none ∧
    check {loan with x := {loan.x with case := {loan.x.case with route := .treasury}}}=none ∧
    check {loan with x := {loan.x with case := {loan.x.case with number := 7}}}=none ∧
    run w (before service) labor=none := by
  repeat' first | apply And.intro | rfl

def ban : Reading := {w with policy := ⟨.openRule,.barred⟩}
def broad : Reading := {w with policy := Trials.literal}
def strict : Reading := {w with moneyFee := false}
def consider (v : Reading) (r : Record) := run v (before r) r
def alternatives (v : Reading) (o : Object) := consider v (task o true)
def rate10 := {labor with award := 10}

theorem forks :
    consider w loan=waitingFor 22 ∧ consider strict loan=none ∧
    consider strict {loan with award := 0}=waitingFor 0 ∧
    consider strict {paidLoan with award := 0}=ended 0 (some .voluntary) ∧
    filed strict (before loan) loan.x.case.suit filingDate=true ∧
    consider strict labor=waitingFor 22 ∧ consider strict service=waitingFor 22 ∧
    consider ban labor=none ∧ consider ban service=none ∧ consider ban loan=waitingFor 22 ∧
    alternatives w (.work 51)=none ∧ alternatives w (.service 71)=none ∧
    alternatives broad (.work 51)=waitingFor 22 ∧ alternatives broad (.service 71)=waitingFor 22 ∧
    consider w rate10=waitingFor 20 ∧ consider {w with criterion := .exceeds} rate10=none ∧
    consider {w with criterion := .exceeds} labor=waitingFor 22 ∧
    consider w (money 0)=none := by
  repeat' first | apply And.intro | rfl



def spy (r : Record) :=
  {r with x := {r.x with valuation := fun f _ =>
    ⟨f.suit.closed.isNone,f.suit.completed.isNone,true⟩}}

theorem indirect :
    allowed reading .principles (spy until16).x 11=false ∧
    check (spy until16)=waitingFor 22 ∧ check (spy closes)=ended 11 ∧
    check (spy (completed labor ⟨10,4⟩))=ended 11 ∧
    check (spy (stopAt ⟨8,0⟩))=none ∧
    check (spy (completed labor ⟨8,0⟩))=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Act.Cut.Tests
