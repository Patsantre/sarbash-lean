import Dogma.PolicyLiabilityResult
import Dogma.CessionPolicyTests
set_option autoImplicit false
namespace Dogma.Cession.Policy.Liability.Tests
open Dogma.Cession.Policy.Tests (original coverage a b f)
def first := {a with receipt:={a.receipt with what:={a.receipt.what with units:=40}}}
def third : Tranche := ⟨62,12,⟨53,35,⟨5,2⟩,⟨87,6,3,.money 1,10⟩⟩,⟨6,2⟩⟩
def insured := {f with duty:={coverage with units:=110}, right:={original with b:={original.b with units:=100}}}
def contract (k : Nat) :=
  {insured with right:={insured.right with b:={insured.right.b with basis:=.agreement,source:=k}}}
def file (c : Claim) : File := ⟨12,⟨2,1⟩,c.right.b,c.duty,.yes⟩
def d := file (contract 91)
def earlier : Moment := ⟨4,1⟩
def seen : Moment := ⟨4,2⟩
def last : Moment := ⟨6,2⟩
def view (s : Share) :=
  (s.acquired.b.creditor,s.acquired.b.debtor,s.acquired.b.source,s.acquired.b.basis,
    s.acquired.b.units,s.prior.b.units,s.atDate)
def result (doc : File) (c : Claim) :=
  (answers doc c [first] seen).map fun p => p.entries.map fun r => r.transfer.map view

theorem liability :
    step (contract 91) first seen 100=none ∧
    result d (contract 91)=[[some (6,2,91,.agreement,40,60,earlier)]] ∧
    result (file insured) insured=[[some (6,2,12,.injury,40,60,earlier)]] ∧
    (step insured first seen 100).map view=some (6,2,12,.injury,40,60,earlier) ∧
    check d (contract 91) [first] earlier=.pending ∧
    check d (contract 91) [first] seen=.ready ∧
    (contract 91).duty.direct first.receipt=true ∧
    (contract 91).right.b.direct first.receipt=false := by
  repeat' first | apply And.intro | rfl

def foreign := {insured with right:={insured.right with b:={insured.right.b with source:=13}}}
def swapped := {contract 91 with duty:={insured.duty with source:=72}}
theorem misbound :
    (change foreign.right (eventAt foreign first 100) seen true).map view=
      some (6,2,13,.injury,40,60,earlier) ∧
    check (file foreign) foreign [first] seen=.invalid ∧
    result d (contract 92)=[] ∧ result d insured=[] ∧
    check {d with incident:=13} (contract 91) [first] seen=.invalid ∧
    check d swapped [first] seen=.invalid ∧
    check d (contract 91) [{first with event:=13}] seen=.invalid ∧
    check d (contract 91) [{first with receipt:={first.receipt with
      what:={first.receipt.what with recipient:=2}}}] seen=.invalid ∧
    check d (contract 91) [{first with uid:=first.receipt.uid}] seen=.invalid := by
  repeat' first | apply And.intro | rfl

def shortRight := {contract 91 with right:={(contract 91).right with
  b:={(contract 91).right.b with units:=80}}}
def three := [first,b,third]
def audit (u v : Evidence) :=
  (answers {file shortRight with responsible:=v}
    {shortRight with applicable:=u} three last).map fun p =>
      (p.applies,p.responsible,p.entries.map (fun r=>r.received.what.units),
       p.entries.map moved,total p.entries)
theorem exhausted :
    audit .yes .yes=[(true,true,[40,60,10],[40,40,0],80)] ∧
    check (file shortRight) shortRight [first,b,third,third] last=.invalid ∧
    check (file shortRight) shortRight [first,b,{third with uid:=b.uid}] last=.invalid ∧
    check (file shortRight) shortRight [first,third,b] last=.invalid ∧
    check (file shortRight) shortRight [first,b,{third with receipt:={third.receipt with
      what:={third.receipt.what with units:=11}}}] last=.invalid ∧
    check (file shortRight) shortRight three ⟨6,1⟩=.pending := by
  repeat' first | apply And.intro | rfl

theorem oneCause :
    audit .unknown .unknown=
      [(false,false,[40,60,10],[0,0,0],0),(false,true,[40,60,10],[0,0,0],0),
       (true,false,[40,60,10],[0,0,0],0),(true,true,[40,60,10],[40,40,0],80)] ∧
    audit .yes .no=[(true,false,[40,60,10],[0,0,0],0)] ∧
    audit .yes .conflict=[] ∧
    check {d with responsible:=.conflict} (contract 91) [first] seen=.disputed := by
  repeat' first | apply And.intro | rfl

theorem noMix (u v : Evidence) (p : Account)
    (h : p ∈ answers {file shortRight with responsible:=v}
      {shortRight with applicable:=u} three last) :
    total p.entries=0 ∨ total p.entries=80 := by
  rw [(amounts h).2.1]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl
end Dogma.Cession.Policy.Liability.Tests
