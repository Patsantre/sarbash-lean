import Dogma.Estimate


set_option autoImplicit false
namespace Dogma.Injury.Estimate.Outage
structure Client where
  who : Person
  margin : Nat
  breakdown : Evidence
  deriving DecidableEq, Repr
structure Shares where
  failure : Nat
  rival : Nat
  deriving DecidableEq, Repr

def margin : List Client → Nat
  | [] => 0
  | c::cs => c.margin + margin cs
def add (c : Client) (cable : Bool) (x : Shares) : Shares :=
  if cable then ⟨x.failure+c.margin,x.rival⟩ else ⟨x.failure,x.rival+c.margin⟩
def possible : List Client → List Shares
  | [] => [⟨0,0⟩]
  | c::cs => c.breakdown.options.bind fun a => (possible cs).map (add c a)
inductive Allocation : List Client → Shares → Prop
  | empty : Allocation [] ⟨0,0⟩
  | outage {c : Client} {cs x} : c.breakdown.allows true=true → Allocation cs x →
      Allocation (c::cs) ⟨x.failure+c.margin,x.rival⟩
  | rival {c : Client} {cs x} : c.breakdown.allows false=true → Allocation cs x →
      Allocation (c::cs) ⟨x.failure,x.rival+c.margin⟩

theorem split (cs x) : x ∈ possible cs ↔ Allocation cs x := by
  induction cs generalizing x with
  | nil =>
    simp [possible]
    exact ⟨fun h => h.symm ▸ Allocation.empty,fun h => by cases h; rfl⟩
  | cons c cs ih =>
    simp only [possible,Joint.collect,List.mem_map,Evidence.option_iff,ih]
    constructor
    · rintro ⟨a,h,x,p,rfl⟩
      cases a
      · exact .rival h p
      exact .outage h p
    intro h
    cases h with
    | outage e tail => exact ⟨true,e,_,tail,rfl⟩
    | rival e tail => exact ⟨false,e,_,tail,rfl⟩

theorem whole (cs x) (h : Allocation cs x) : x.failure+x.rival=margin cs := by
  induction h with
  | empty => rfl
  | outage _ _ ih | rival _ _ ih => simp [margin]; omega

def alternatives (cs : List Client) :=
  if Many.distinct (cs.map Client.who) then
    (possible cs).filter (fun x => decide (0<x.failure)) else []
theorem loss (cs x) : x ∈ alternatives cs ↔
    Many.Distinct (cs.map Client.who) ∧ Allocation cs x ∧ 0<x.failure := by
  simp [alternatives,Price.on,Many.distinct_iff,List.mem_filter,split]
theorem bounded (cs x) (h : x ∈ alternatives cs) :
    0<x.failure ∧ x.failure≤margin cs ∧ x.rival=margin cs-x.failure := by
  obtain ⟨_,u,p⟩ := (loss ..).mp h
  have := whole cs x u
  omega

def applies (cs : List Client) (id : Key) (s : Moment) (r : Option Order) :=
  match decideClaim id s .yes .yes (margin cs) (some false) r with
  | .approximate n => (alternatives cs).filter fun (x : Shares) => n==x.failure
  | _ => []
theorem notAutomatic (cs id s r x) :
    x ∈ applies cs id s r ↔ x ∈ alternatives cs ∧ estimate id s r=.approximate x.failure := by
  change x ∈ (match estimate id s r with
    | .approximate n => (alternatives cs).filter fun (q : Shares) => n==q.failure
    | _ => []) ↔ _
  cases estimate id s r <;> simp [List.mem_filter]

namespace Trials
open Redress.Fault.Trials (day)
def clients (v : Evidence) (n : Nat) : List Client :=
  [⟨21,1,.yes⟩,⟨22,1,.yes⟩,⟨23,n,v⟩,⟨24,1,.no⟩]
def order (n : Nat) : Order := ⟨3,day 9,true,true,true,n⟩
def accept (x : Order) := applies (clients .unknown 1) 3 (day 10) (some x)

theorem examples :
    alternatives (clients .unknown 1)=[⟨2,2⟩,⟨3,1⟩] ∧
    alternatives (clients .conflict 1)=[] ∧
    alternatives (clients .unknown 4)=[⟨2,5⟩,⟨6,1⟩] ∧
    alternatives (⟨21,2,.no⟩::clients .unknown 1)=[] ∧
    applies (clients .unknown 1) 3 (day 10) none=[] ∧
    accept (order 2)=[⟨2,2⟩] ∧ accept (order 3)=[⟨3,1⟩] ∧
    accept (order 4)=[] ∧ accept {order 2 with heardAll:=false}=[] ∧
    accept {order 2 with proportionate:=false}=[] ∧ accept {order 2 with fair:=false}=[] ∧
    accept {order 2 with episode:=7}=[] := by decide
end Trials
end Dogma.Injury.Estimate.Outage
