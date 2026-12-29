import Dogma.CareFinding
import Dogma.CareStandardTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace Dogma.Redress.Fault.Conduct.Notes.Tests
open Conduct.Tests (check dispatch spare usual active agreement)
open Fault.Trials (day info)
def atTime (d i : Nat) := Moment.mk d i
def action (id : Nat) (d : Need) (t : Moment) : Act :=
  ⟨id,4,t,⟨Cases.part,10,d,2⟩⟩
def a := action 41 check (day 2)
def b := action 42 dispatch (day 3)
def c := action 43 spare (atTime 2 3)
def offered (t : Moment) (byWhom:=2) (e:=Evidence.yes) : Submission :=
  ⟨byWhom,day 6,some ⟨t,e⟩⟩
def p : Note := ⟨51,4,atTime 2 1,⟨Cases.part,10,check,2,some 41,some (offered (day 7))⟩⟩
def q : Note := ⟨52,4,atTime 3 1,⟨Cases.part,10,dispatch,2,some 42,some (offered (atTime 7 3))⟩⟩
def n : Note := ⟨53,4,atTime 3 3,⟨Cases.part,10,dispatch,4,none,some (offered (atTime 7 4) 3)⟩⟩
def note : Note := ⟨54,4,atTime 2 4,⟨Cases.part,10,spare,2,some 43,some (offered (atTime 7 3))⟩⟩
def empty : Archive := ⟨[a,b],[]⟩
def ready : Archive := ⟨[a,b],[p,q]⟩
def full : Archive := ⟨[a,c,b],[p,note,q]⟩
def changeNote (w : Description) : Archive := ⟨[a,b],[p,{q with what:=w}]⟩
def submitted (s : Submission) := changeNote {q.what with filed:=some s}
def hidden := changeNote {q.what with filed:=none}
def outsider := changeNote {q.what with maker:=4,filed:=some (offered (day 7) 3)}
def absent := {ready with notes:=[p,n]}
def office (z : Setting) (r : Archive) : Dispute :=
  ⟨z,r,info false,⟨day 6,.yes⟩,none,[],some (day 8)⟩
def read (x : Archive) (t:=day 9) (z:=usual) :=
  judge .business .text (office z x) t
def role := some (2,day 4)
def charged := [(false,Evidence.unknown,Result.burden,role,some (2:Person))]
def freed := [(false,Evidence.yes,Result.diligent,role,(none:Option Person))]
def bad := [(false,Evidence.conflict,Result.inconsistent,role,(none:Option Person))]

theorem duty :
    did usual empty dispatch (day 4)=true ∧ saved usual empty dispatch (day 4)=false ∧
    saved usual hidden dispatch (day 4)=true ∧ saved usual outsider dispatch (day 4)=false ∧
    read ready (day 4)=[(false,.unknown,.pending,none,none)] ∧
    read ready (day 6)=[(false,.unknown,.pending,role,none)] ∧
    read ready (atTime 7 2)=[(false,.unknown,.pending,role,none)] ∧
    read ready (atTime 7 3)=freed ∧ read ready=freed ∧
    read empty=charged ∧ read hidden=charged ∧ read outsider=freed ∧
    read (submitted (offered (day 8) 3))=freed ∧
    read (submitted (offered (atTime 8 1) 3))=charged ∧
    read (submitted (offered (day 7) 3 .no))=charged ∧
    read absent=[(false,.no,.burden,role,some 2)] ∧
    read {ready with notes:=[p,q,n]}=bad ∧
    read (submitted (offered (day 5)))=bad := by
  repeat' first | apply And.intro | rfl

theorem separate :
    read (changeNote {q.what with context:=11})=charged ∧
    read (changeNote {q.what with need:=spare})=charged ∧
    read (changeNote {q.what with debt:={Cases.part with debtor:=8}})=charged ∧
    read (changeNote {q.what with debt:={Cases.part with key:=17}})=charged ∧
    read (changeNote {q.what with event:=some 41})=bad ∧
    read {ready with acts:=[a]}=bad ∧
    read {ready with acts:=[a,{b with what:={b.what with actor:=3}}]}=bad ∧
    read {ready with acts:=[a,{b with time:=atTime 3 1}]}=bad ∧
    read {ready with notes:=[p,{q with uid:=42}]}=[] ∧
    read {ready with notes:=[p,p]}=[] ∧
    read {ready with notes:=[q,p]}=[] := by
  repeat' first | apply And.intro | rfl

def byRule (z : Extra) (r:=ready) := read r (day 9) (active z)
theorem required :
    byRule agreement=[(true,.unknown,.burden,role,some 2)] ∧
    byRule agreement full=[(true,.yes,.diligent,role,none)] ∧
    byRule {agreement with inForce:=.unknown}=
      [(false,.yes,.diligent,role,none),(true,.unknown,.burden,role,some 2)] ∧
    byRule {agreement with origin:=.law 60}=[(true,.unknown,.burden,role,some 2)] ∧
    byRule {agreement with origin:=.wish 3}=freed ∧
    byRule {agreement with context:=11}=freed ∧
    byRule {agreement with inForce:=.no}=freed ∧
    byRule {agreement with inForce:=.conflict}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Conduct.Notes.Tests
