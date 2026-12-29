import Dogma.ForfeitForms
import Dogma.ForfeitPressure
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Forfeit.Law.File
open Redress.Fault.Trials (day)
open Writing.Trials (sale office draft)
open Law.Trials (act clause wage)
namespace Test

def p := Forfeit.Trials.taxi true
def rent (n : Nat) (other := true) :=
  {office with subject:=[(p.file.breach.debt,.delay)],tariff:=clause n,other:=other}
def terms (n : Nat) (ok := true) (higher := Evidence.yes) (s := Proof.openForm) : Terms :=
  ⟨some (act p.file.breach.debt higher),some (rent n ok),s,day 0,none,1⟩
def displayed (v : Writing.Reading) (x : Terms) :=
  (results v x p).map Row.quote
def sure (v : Writing.Reading) (x : Terms) := unique (results v x p)
def impossible :=
  {terms 160 with proof:=.established,draft:=some {rent 160 with separate:=false,main:=.oral,form:=.signed}}
def self :=
  {p with file:={p.file with breach:={p.file.breach with debt:={p.file.breach.debt with creditor:=2}}}}

theorem indifference :
    displayed .citation (terms 100)=[floor wage,floor wage,floor wage,floor wage] ∧
    sure .citation (terms 100)=some (floor wage) ∧
    sure .author (terms 160 false)=some (floor wage) ∧
    sure .citation (terms 160 false)=some (floor wage) ∧
    sure .author (terms 160 true .no)=some (floor wage) ∧
    displayed .author (terms 160)=[floor wage,higher (clause 160),
      higher (clause 160),higher (clause 160)] ∧
    sure .author (terms 160)=none ∧
    sure .author (terms 40)=some (floor wage) ∧
    sure .citation (terms 40)=none ∧
    sure .citation (terms 160 true .yes .notProved)=some .documents ∧
    displayed .citation (terms 160 true .yes .clash)=[] := by
  repeat' first | apply And.intro | rfl

theorem onePaper :
    Writing.rule .author (draft 1 0 1 0) sale .delay .yes=.effective ∧
    versions (some (draft 1 0 1 0)) .established=[] ∧
    versions (some (draft 1 0 1 1)) .established=[(some (draft 1 0 1 1),.yes)] ∧
    versions (some (draft 1 0 1 0)) .openForm=[(some (draft 0 0 1 0),.yes)] ∧
    displayed .author impossible=[] ∧
    displayed .author {impossible with draft:=some (rent 160)}=[higher (clause 160)] ∧
    results .author (terms 160) self=[] ∧
    versions (some {office with debtor:=office.creditor}) .established=[] := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Forfeit.Law.File

namespace Dogma.Forfeit.Law.Pressure



def series (v : Reading) (s : Situation) (i m : Item Message) (r : Item Response)
    (form : Writing.Form) (proof : Evidence) :=
  if chain v s [i,m] && i.uid != r.uid && status s m (some r) form proof==.effective then
    some (amount .author s m (some r) form proof,amount .citation s m (some r) form proof)
  else none

theorem three (v s i m r f p z) :
    series v s i m r f p=some z ↔
    chain v s [i,m]=true ∧ i.uid≠r.uid ∧ asProposed s m=true ∧
    Accepted s m (some r) ∧ f≠.oral ∧ p=.yes ∧
    z=([floor (fixed s.original)],[Ruling.reductionOpen]) := by
  have same (h : status s m (some r) f p=.effective) :
      amount .author s m (some r) f p=[floor (fixed s.original)] ∧
      amount .citation s m (some r) f p=[.reductionOpen] := by
    obtain ⟨a,_,_,rfl⟩ := (valid_iff ..).mp h
    exact ⟨unchanged _ _ _ _ _ a,unresolved _ _ _ _ _ h⟩
  by_cases h : status s m (some r) f p=.effective
  · obtain ⟨a,g,u,q⟩ := (valid_iff ..).mp h
    obtain ⟨x,y⟩ := same h
    subst p
    simp [series,h,x,y,a,g,u,eq_comm (a:=z),and_assoc]
  · have no := mt (valid_iff ..).mpr h
    simp only [series,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,h,and_false,if_false]
    exact iff_of_false (by intro u;cases u) (fun a => no ⟨a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1⟩)

theorem fresh (v s i m r f p z) (h : series v s i m r f p=some z) :
    i.uid≠m.uid ∧ i.uid≠r.uid ∧ m.uid≠r.uid ∧ i.time.earlier m.time=true ∧
      m.time.earlier r.time=true := by
  obtain ⟨a,b,_,⟨r',g,_,q,_,_,_,_,t,_⟩,_⟩ := (three ..).mp h
  cases g
  have m' := ((chain_iff ..).mp a).1
  have k := (Trace.ordered_iff ..).mpr m'
  simp [Trace.ordered] at k
  exact ⟨k.1,b,Ne.symm q,k.2,t⟩

namespace Example
theorem joined :
    chain .printed sample [urge,draft]=true ∧
    status sample draft (some {reply with uid:=1}) .signed .yes=.effective ∧
    series .printed sample urge draft {reply with uid:=1} .signed .yes=none ∧
    series .printed sample urge draft {reply with uid:=2} .signed .yes=none ∧
    series .printed sample urge draft reply .signed .yes=
      some ([floor (fixed 100)],[.reductionOpen]) ∧
    series .inferred sample urge draft reply .signed .yes=none ∧
    series .printed sample urge draft reply .oral .yes=none := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.Forfeit.Law.Pressure
