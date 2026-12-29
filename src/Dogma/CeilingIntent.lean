import Dogma.CappedRemedy
import Dogma.UnitedIntent
import Dogma.ForfeitLedger



set_option autoImplicit false
namespace Dogma.Redress.Cap.Intent
open Guarantee.Ceiling (Blame)
inductive Severance where | part | whole deriving DecidableEq, Repr
inductive Unproved where | proofRisk | leaveOpen deriving DecidableEq, Repr

structure File where
  facts : Fault.File
  finding : Fault.Finding
  cut : Moment
  loss : Loss
  entry : Entry
  statute : Option Law
  terms : Clause
  docket : Docket

def agrees (x : File) :=
  parties x.entry.incident.debt x.terms && x.terms.signed.through x.cut &&
  x.terms.signed != x.entry.incident.event

def blame (x : File) := Fault.Intent.assess x.facts x.finding x.cut false

def options (risk : Unproved) : Blame → List Bool
  | .intent => [true]
  | .absence => [false]
  | .burden => if risk=.proofRisk then [true] else [false,true]
  | .unsettled => [false,true]

def Consistent (r : Unproved) (b : Blame) (i : Bool) :=
  match b with
  | .intent => i=true
  | .absence => i=false
  | .burden => r=Unproved.leaveOpen ∨ i=true
  | .unsettled => True

theorem options_iff (r b i) : i ∈ options r b ↔ Consistent r b i := by
  cases r <;> cases b <;> cases i <;> simp [options,Consistent]



def adjusted (x : File) (v : Severance) (i : Bool) :=
  let c := x.terms
  {c with intent:=c.intent && i, otherBar:=c.otherBar || (i && !c.intent) || (v==Severance.whole && void401 x.entry c)}

def live (x : File) := Fault.Intent.merged x.facts x.finding x.cut
def ask (x : File) (r : Reach) (v : Severance) (i : Bool) :=
  payable .business .text (live x) x.cut x.loss r x.entry x.statute (adjusted x v i) x.docket

structure Ruling where
  evidence : Blame
  intentionalBranch : Bool
  voidBy400 : Bool
  textBy401 : Bool
  amount : Nat
  deriving Repr, DecidableEq
def result (x : File) (r : Reach) (b : Blame) (i : Bool) (n : Nat) : Ruling :=
  ⟨b,i,void400 r x.entry x.statute x.terms,void401 x.entry x.terms,n⟩

def views (x : File) (r : Reach) (v : Severance) (risk : Unproved) : List Ruling :=
  if agrees x then
    match blame x with
    | none => []
    | some b => (options risk b).filterMap fun i => (ask x r v i).map (result x r b i)
  else []

theorem views_iff (x r v risk b i n) :
    result x r b i n ∈ views x r v risk ↔
    agrees x=true ∧ blame x=some b ∧ Consistent risk b i ∧ ask x r v i=some n := by
  cases h : agrees x <;> cases k : blame x <;>
    simp [views,h,k,Forfeit.mapped,Option.map_eq_some',result,options_iff]
  all_goals constructor
  all_goals first
    | rintro ⟨u,a,p,q,e,rfl,rfl⟩;subst b;exact ⟨rfl,a,q⟩
    | rintro ⟨rfl,a,q⟩;exact ⟨_,a,n,q,rfl,rfl,rfl⟩

theorem amount (x r v i n) (h : ask x r v i=some n) :
    (live x).breach=x.entry.incident ∧ x.loss.units=full x.entry ∧
    Fault.liable (Fault.resolve .business .text (live x) x.cut)=.yes ∧
    due r x.entry x.statute (adjusted x v i) x.cut=n := by
  obtain ⟨j,g,k,_,_,m,_⟩ := (payable_iff ..).mp h
  exact ⟨j,g,k,m⟩
end Dogma.Redress.Cap.Intent
