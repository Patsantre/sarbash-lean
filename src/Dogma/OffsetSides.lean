import Dogma.OffsetVeto
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Dogma.Offset.Veto.Examples
open Hearing.Examples Register

def classification (a b : Kind) : Issue := ⟨.no,.no,{},a,b⟩

def subject (a b : Kind) (v : Social := .either) (f := normal) :=
  canNet {} v (classification a b) f (atDay 3)
theorem social :
    subject .other .life=false ∧ subject .other .health=false ∧
    subject .support .other=false ∧ subject .alimony .other=false ∧
    subject .alimony .other .recipient=true ∧ subject .other .alimony .recipient=false ∧
    subject .other .alimony .recipient later=false ∧
    subject .other .other .either later=true := by
  repeat' first | apply And.intro | rfl

def rotate (f : Hearing.File) (id : Nat) : Hearing.File :=
  let d := f.d
  let change := {d.notice.what with fromParty:=d.passive.b.creditor,toParty:=d.active.b.creditor,active:=d.passive.b.key,passive:=d.active.b.key}
  {f with d:={d with active:=d.passive,passive:=d.active,notice:={d.notice with uid:=id,what:=change}},bornActive:=f.bornPassive,bornPassive:=f.bornActive,canPrepay:=false}
def old (day := 2) :=
  {normal with d:={normal.d with passive:={normal.d.passive with expiry:=some (atDay day)}}}
theorem direction :
    closePair (old 2)=some ⟨0,4,0,8⟩ ∧
    closePair (old 2) 3 {view:={expiry:=.both}}=some ⟨8,12,0,0⟩ ∧
    closePair (rotate (old 2) 44)=some ⟨12,8,0,0⟩ ∧
    closePair (rotate (old 2) 44) 3 {view:={expiry:=.both}}=some ⟨12,8,0,0⟩ ∧
    closePair (rotate (old 3) 44) 3 {view:={expiry:=.both}}=some ⟨4,0,0,8⟩ := by
  repeat' first | apply And.intro | rfl

def restricted (byParty onClaim : Nat) (above := 0) :=
  Issue.mk .no .yes ⟨some byParty,some onClaim,above⟩ .other .other
def admitCase (i : Issue) (f := normal) := canNet {} .either i f (atDay 3)
theorem scope :
    admitCase (restricted 1 20)=false ∧ admitCase (restricted 2 20)=true ∧
    admitCase (restricted 1 20) (rotate normal 44)=true ∧
    admitCase (restricted 1 25)=true ∧ admitCase (restricted 1 20 12)=true ∧
    admitCase (restricted 1 20 11)=false ∧
    admitCase {law:=.yes,contract:=.no}=false ∧
    barredBy .either {law:=.unknown,contract:=.no} normal.d.notice.what=.unknown ∧
    barredBy .either {law:=.unknown,contract:=.yes} normal.d.notice.what=.yes ∧
    barredBy .either {law:=.conflict,contract:=.yes} normal.d.notice.what=.conflict := by
  repeat' first | apply And.intro | rfl



def pair (k : Nat) :=
  let f := record 1 2 1
  {f with d:={f.d with active:=money k 1 true 2,notice:=⟨k,17,atDay 1,⟨1,2,k,20,1,none⟩⟩}}
def acts (i : Key) : Option Hearing.File :=
  if i=10 then some (pair 10) else if i=11 then some (rotate (pair 11) 11) else none
def mixed : Registry :=
  {rights:=fun j => if j=10 ∨ j=11 then some (money j 1 true 2) else
     if j=20 then some (money 20 2 false 1) else none,
   born:=fun _ => some (atDay 0),acts:=acts,copies:=fun k => (acts k).map fun f => ⟨k,f.d.notice.what⟩}
theorem opposite :
    Register.Tests.read [Register.Tests.receipt 1 10 2 1,Register.Tests.receipt 2 11 2 2 1]
        (atDay 3) mixed=some (1,1,2,0,0) ∧
    Register.Tests.read [Register.Tests.receipt 1 10 2 1,Register.Tests.receipt 2 11 2 2 2]
        (atDay 3) mixed=some (1,0,1,0,0) := by exact ⟨rfl,rfl⟩

end Dogma.Offset.Veto.Examples
