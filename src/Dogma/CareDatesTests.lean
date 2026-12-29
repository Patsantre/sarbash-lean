import Dogma.CareDates
import Dogma.CareFindingTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace Dogma.Redress.Fault.Conduct.Notes.Dates

theorem inForce (r u a d t f) (h : (true,f)∈filesAt r .fresh u a d t)
    (k : Ground.effort f t=.yes) :
    ∃ e∈u.archive.acts,timely u.standardOfCare d e=true ∧ a.starts.through e.time=true ∧
      ∃ p∈u.archive.notes,p.time.through (Fault.record u.close t)=true ∧ linked u.standardOfCare d p=true ∧
        weight p (Fault.record u.close t)=.yes ∧ reports u.standardOfCare d p e=true := by
  obtain ⟨_,s,_,rfl⟩ := (available ..).mp h
  apply afterStart
  have mem (xs : List Need) : d∈xs++[d] := by
    induction xs with
    | nil => exact .head _
    | cons x xs ih => exact .tail _ ih
  have v : d∈requires u.standardOfCare true := by simpa [requires,s.2.1,s.2.2.1] using mem u.standardOfCare.usual
  exact (together ..).mp k d v

namespace Tests
open Fault.Trials (day)
open Conduct.Tests (active agreement spare)
open Notes.Tests (office ready full a b c p q note atTime offered)
def d := day 9
def read (r : At) (v : Credit) (s : Extra) (book:=full) :=
  (filesAt r v (office (active s) book) s spare d).map fun y =>
    (y.1,Ground.effort y.2 d,resolve .business .text y.2 d)
def starts := {agreement with starts:=day 3}
def ends := {agreement with ends:=some (day 4)}
def given := [(true,Evidence.yes,Result.diligent)]
def unknown := [(true,Evidence.unknown,Result.burden)]
def ordinary := [(false,Evidence.yes,Result.diligent)]
def just := {agreement with starts:=atTime 2 3}
def contested := {note with what:={note.what with filed:=some (offered (day 7) 3 .conflict)}}
def clear : Archive := ⟨[a,c,b],[p,contested,q]⟩
def denied := {note with uid:=56,time:=atTime 3 3,what:={note.what with event:=none}}
def contrary : Archive := ⟨[a,c,b],[p,note,q,denied]⟩

theorem sooner :
    read .violation .result starts=given ∧ read .deadline .result starts=given ∧
    read .violation .fresh starts=unknown ∧ read .deadline .fresh starts=unknown ∧
    read .deadline .fresh just=given ∧
    read .deadline .fresh {just with starts:=atTime 2 4}=unknown ∧
    read .deadline .fresh starts clear=[(true,.conflict,.inconsistent)] ∧
    read .deadline .fresh starts contrary=[(true,.no,.burden)] ∧
    read .deadline .result starts contrary=[(true,.conflict,.inconsistent)] := by
  repeat' first | apply And.intro | rfl

theorem expires :
    read .violation .fresh ends ready=ordinary ∧ read .deadline .fresh ends ready=unknown ∧
    read .deadline .fresh ends=given ∧
    read .violation .fresh {ends with ends:=some ⟨4,1⟩} ready=unknown ∧
    read .deadline .fresh {ends with ends:=some (day 3)} ready=ordinary ∧
    read .deadline .fresh {ends with ends:=some ⟨3,1⟩} ready=unknown ∧
    read .deadline .fresh {ends with inForce:=.unknown} ready=ordinary++unknown ∧
    read .deadline .fresh {ends with inForce:=.conflict} ready=[] ∧
    read .deadline .fresh {ends with origin:=.wish 3} ready=ordinary ∧
    read .deadline .fresh {ends with starts:=⟨3,1⟩} ready=ordinary ∧
    read .violation .fresh {ends with starts:=⟨3,1⟩,ends:=none} ready=[] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Fault.Conduct.Notes.Dates
