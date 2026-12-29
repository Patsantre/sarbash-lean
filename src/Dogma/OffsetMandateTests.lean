import Dogma.OffsetEntry
import Dogma.DelegatedPapers
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 27000
namespace Dogma.Offset.Register.Audit.Mandate
open Actor Foreign

def more (t : Tender) (ys : List (Item Order)) :=
  Delegated.put t (t.frame.directions++ys)

theorem later (a : Moment) (t : Tender) (ys : List (Item Order))
    (h : ∀ x ∈ ys, x.time.through a ≠ true) :
    atCut a (more t ys)=atCut a t := by
  have same (xs : List (Item Order)) :
      (xs++ys).filter (fun x => x.time.through a)=xs.filter (fun x => x.time.through a) := by
    induction xs with
    | nil => exact List.filter_eq_nil.mpr h
    | cons x xs ih =>
      cases w : x.time.through a <;> simp [List.filter_cons,w,ih]
  simp only [atCut,more,Delegated.put,same]

theorem sameAuthority (v d) (t : Tender) (ys : List (Item Order))
    (h : ∀ x ∈ ys, x.time.through t.frame.proposal.time ≠ true) :
    support v d (more t ys)=support v d t := by
  rw [←asIssued v d (more t ys)]
  change support v d (atCut t.frame.proposal.time (more t ys))=_
  rw [later _ _ _ h,asIssued]

namespace Check
open Dogma.Offset.Register.Tests Audit.Trial

def extra :=
  let f := effective 32 10 20
  {f with d:={f.d with delegated:=some (grant true)}}
def foreignFile := {Register.Tests.source with acts:=fun j => if j=32 then some extra else application j}
def run (m : Copies) := summary foreignFile {} [x,q] m
def readBoth (u : Original) : Copies :=
  .grounded (fun k => if k=131 then some (version (effective 31 10 20)) else some u)
def normal := some ([first,⟨42,.net 32 10 20 2,none⟩],5,0,true,(none : Option (Key × Issue)))

theorem apart :
    reciprocal extra.d.active.b extra.d.passive.b=true ∧
    support .listed extra.d (grant true)=false ∧
    run (sample (some stated))=trouble (.wrongRoute 132) ∧
    run (sample (some (version extra)))=normal ∧
    run (readBoth stated)=normal ∧
    run (readBoth (version extra))=trouble (.wrongRoute 132) ∧
    run (readBoth {stated with route:=.assignment 1 ⟨1,0⟩ true})=trouble (.wrongRoute 132) ∧
    run (readBoth {stated with sent:=⟨1,1⟩})=trouble (.wrongTime 132) := by
  repeat' first | apply And.intro | rfl

def third (t : Tender) : Hearing.File :=
  {d:={request 60 60 none with delegated:=some t},bornActive:=⟨0,0⟩,bornPassive:=⟨0,0⟩}
def cabinet (t : Tender) : Registry :=
  let f := third t
  {rights:=fun k => if k=7 then some f.d.passive else if k=9 then some f.d.active else none
   born:=fun _ => some ⟨0,0⟩
   acts:=fun k => if k=17 then some f else none
   copies:=fun k => if k=130 then some ⟨17,f.d.notice.what⟩ else none}
def see (t : Tender) (proof : Tender) (exactCopy := false) :=
  let g := fun _ : Key => some (version (third proof))
  let m := if exactCopy then Copies.compared g else .grounded g
  let ev := receipt 81 130 10 1 20
  (explainAll m (cabinet t) {} [ev] ⟨10,1⟩).map fun v =>
    (v.ledger.offset 9,v.ledger.offset 7,v.lines.map Line.because,v.failure)

def note (s : Moment) (uid := 86) := more (grant true) [{Delegated.paper with time:=s,uid:=uid}]
def posted := some (60,60,[(none : Option Refusal)],(none : Option (Key × Issue)))
def different := some (0,0,([] : List (Option Refusal)),some (81,Issue.wrongRoute 130))
def refused := some (0,0,[some Refusal.ineligible],(none : Option (Key × Issue)))

theorem files :
    see (grant true) (grant true)=posted ∧
    see (note ⟨20,7⟩) (grant true) true=different ∧
    see (note ⟨20,7⟩) (grant true)=posted ∧
    see (grant true) (note ⟨20,7⟩)=posted ∧
    see (note ⟨8,1⟩) (grant true)=different ∧
    see (note ⟨8,2⟩) (grant true)=posted ∧
    see (note ⟨8,1⟩ 6) (note ⟨8,1⟩ 6)=refused ∧
    see (grant false) (grant false)=refused ∧
    atCut ⟨8,1⟩ (note ⟨8,2⟩)=grant true ∧
    atCut ⟨10,1⟩ (note ⟨8,2⟩)=note ⟨8,2⟩ := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Offset.Register.Audit.Mandate
