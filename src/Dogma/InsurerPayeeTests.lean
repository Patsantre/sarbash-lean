import Dogma.InsurerFunds
import Dogma.InsuranceBatchTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee
open Liability
open Dogma.One.Injury.Title
namespace Examples
open Tests (day stamp last dossier a b cert)

def send (x : Tranche) (toP := 29) :=
  {x with receipt:={x.receipt with what:={x.receipt.what with recipient:=toP}}}
def wrong := send b
def note (x : Tranche) (o := Evidence.no) (when := stamp) (who := 22) : Finding :=
  ⟨x.uid,x.event,x.receipt,who,when,o⟩
def caseOf (xs : List Tranche) (ns : List Finding) (t := last) :=
  inspect (dossier xs) cert ns day t
def numbers (z : Decision) :=
  z.answers.map fun r => (r.received,r.proved,r.insurer.b.units,r.original.b.units)
def run (x : Tranche) (ns := [note wrong]) (t := last) := numbers (caseOf [a,x] ns t)
def loose (x : Tranche) := run x [note x]

theorem other :
    run b []=[(74,74,74,23)] ∧ run b [] stamp=[(74,31,74,23)] ∧
    (caseOf [a,wrong] [note wrong]).before=[] ∧
    (caseOf [a,wrong] [note wrong]).damage.payments=[a.receipt,wrong.receipt] ∧
    (caseOf [a,wrong] [note wrong]).otherWires.map Tranche.receipt=[wrong.receipt] ∧
    run wrong=[(31,31,31,66)] ∧
    numbers (caseOf [wrong,a] [note wrong])=[(31,31,31,66)] ∧
    numbers (caseOf [wrong] [note wrong])=[(0,0,0,97)] ∧
    (caseOf [a,wrong] []).notExplained.map Tranche.uid=[102] ∧
    run wrong []=[] ∧ run wrong [note wrong .unknown]=[] ∧
    run wrong [note wrong .yes]=[] ∧ run wrong [note wrong .conflict]=[] := by
  repeat' first | apply And.intro | rfl

theorem document :
    run wrong [note wrong .no last] stamp=[] ∧ run wrong [note wrong .no last]=[(31,31,31,66)] ∧
    run wrong [note wrong .no ⟨2,0⟩]=[] ∧
    run wrong [note wrong,note wrong .yes last] stamp=[(31,31,31,66)] ∧
    run wrong [note wrong,note wrong .yes last]=[] ∧ run wrong [note wrong,note wrong]=[] ∧
    run wrong [{note wrong with beneficiary:=29}]=[] ∧
    run wrong [{note wrong with onEntry:=103}]=[] ∧ run wrong [note b]=[] ∧
    run wrong [{note wrong with loss:=58}]=[] ∧
    run (send b 30)=[] ∧ loose (send b 30)=[(31,31,31,66)] := by
  repeat' first | apply And.intro | rfl

theorem allWires :
    loose {wrong with event:=58}=[] ∧ loose {wrong with uid:=101}=[] ∧
    loose {wrong with receipt:={wrong.receipt with uid:=201}}=[] ∧
    loose {wrong with receipt:={wrong.receipt with uid:=101}}=[] ∧
    loose {wrong with receipt:={wrong.receipt with time:=⟨2,0⟩}}=[] ∧
    loose {wrong with receipt:={wrong.receipt with deal:=73}}=[] ∧
    loose {wrong with receipt:={wrong.receipt with what:={wrong.receipt.what with giver:=34}}}=[] ∧
    loose {wrong with receipt:={wrong.receipt with what:={wrong.receipt.what with forKey:=59}}}=[] ∧
    loose {wrong with known:=⟨2,0⟩}=[] ∧
    run {wrong with receipt:={wrong.receipt with time:=stamp,uid:=201}} []=[(31,31,31,66)] := by
  repeat' first | apply And.intro | rfl


def startAt : Moment := ⟨1,1⟩
def terms : Replacement.Attributes := ⟨⟨13,4⟩,some 3,some 8⟩
def debt : Bond := ⟨62,81,62,.injury,14,26,.doAct,.money 7,97⟩
def duty : Bond := ⟨63,82,90,.statute,38,26,.doAct,.money 7,111⟩
def pay (id n : Nat) (k : Moment) : Tranche :=
  ⟨id,62,⟨id+400,82,day,⟨63,38,26,.money 7,n⟩⟩,k⟩
def first := pay 101 31 last
def misdirect := send (pay 102 43 stamp)
def original : Dossier :=
  ⟨⟨62,81,startAt,⟨.property 76,26,14,true,true,true⟩⟩,⟨.property 76,26,startAt⟩,
    .property 76,⟨62,81,⟨1,2⟩,14,26,.property 76,97,7,terms⟩,duty,62,.yes,
    ⟨62,startAt,debt,duty,.yes⟩,[first,misdirect]⟩
def otherCert : Certificate := ⟨62,.property 76,duty,.yes⟩
def reverseProof (t) := inspect original otherCert [note misdirect .no stamp 26] day t

theorem actual :
    (reverseProof last).before=[] ∧ numbers (reverseProof stamp)=[(31,0,31,66)] ∧
    numbers (reverseProof last)=[(31,31,31,66)] ∧
    (reverseProof last).damage.payments=[first.receipt,misdirect.receipt] ∧
    Dogma.Received duty day [first.receipt,misdirect.receipt] 31 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact (received_iff ..).mp rfl

end Examples
end Dogma.Cession.Policy.Insurance.Batch.Payee
