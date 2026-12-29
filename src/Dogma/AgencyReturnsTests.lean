import Dogma.AgencyReturns
import Dogma.AgencyThirdTests
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Agency.Other.Settled.Trials
open Replacement Competition.Selected Competition.Selected.Tests Other.Tests

def pass (p n : Nat) (u:=20) (whom:=68) : Ledger.Pay :=
  ⟨70+p,17,⟨9,p⟩,⟨8,whom,u,.money 1,n⟩⟩
def full := [pass 2 37]
def revoked := Recipient.Capacity.revoked false false true
def ask (c : Recipient.Capacity) (xs : List Ledger.Pay) (p:=2) (q:=paper37)
    (v:=Recipient.Reading.author) :=
  (claim v (papers q.f.t c) q xs ⟨9,p⟩).map fun r =>
    (r.predecessor,r.remaining,r.acquired.creditor,r.acquired.debtor,r.acquired.units)
def yes := some (20,63,30,10,37)
def by82 (c : Recipient.Capacity) (xs : List Ledger.Pay) :=
  let a := paper37.f
  let q := {paper37 with f:={a with t:=sendTo a.t 82}}
  let f : Recipient.File := ⟨a.bond,[⟨82,20,7,17,c⟩],[],false⟩
  (claim .author f q xs ⟨9,2⟩).map fun r =>
    (r.predecessor,r.remaining,r.acquired.creditor,r.acquired.debtor,r.acquired.units)

theorem already :
    ask .valid [] 0=none ∧ ask .valid [] 1=yes ∧ ask .valid full=yes ∧
    by82 .valid []=yes ∧ by82 revoked []=yes ∧ by82 .none [pass 2 37 20 82]=yes ∧
    by82 .none full=none ∧
    ask revoked [] 1=yes ∧ ask revoked full=yes ∧
    duty (papers paper37.f.t revoked) .listed paper37.f.t=none ∧
    ask (.revoked true false true) []=none ∧
    ask (.revoked false false false) []=yes ∧
    ask (.revoked false false false) [] 2 paper37 .requireDisplay=none ∧
    ask .forged []=none ∧ ask .forged full 1=none ∧ ask .forged full=yes ∧
    ask .none [pass 2 12,pass 3 25]=some (20,88,30,10,12) ∧
    ask .none [pass 2 12,pass 3 25] 3=yes ∧
    cover37∈allocate .author (papers paper37.f.t .none) paper37 full ⟨9,2⟩ (dossier paper37.f) := by
  repeat' first | apply And.intro | rfl | decide

def gift := {paper37 with f:={paper37.f with gift:=some ⟨30,10,7,true,true⟩}}
def check (q : File) := ask .none full 2 q
theorem limit :
    ask .none [pass 2 37 21]=none ∧ ask .none [pass 2 37 20 67]=none ∧
    ask .none [{pass 2 37 with uid:=8}]=none ∧
    ask .none [{pass 2 37 with what:={(pass 2 37).what with forKey:=9}}]=none ∧
    ask .none [pass 2 37,pass 3 1] 3=none ∧
    check {paper37 with limit:={monetaryPartBan:=true}}=none ∧
    check {paper37 with f:={paper37.f with received:=false}}=none ∧
    check {paper37 with f:={paper37.f with independentInterest:=false}}=none ∧
    check {paper37 with f:={paper37.f with otherCompensation:=37}}=none ∧
    check gift=none ∧ check {gift with transition:=.quotation}=yes := by
  repeat' first | apply And.intro | rfl | decide
end Dogma.Agency.Other.Settled.Trials
