import Dogma.EndingWithoutPact
import Dogma.EndLawLineTests
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3300000
namespace Dogma.EndConsequences.Reach.Specific.Apart.Tests
open EndScope
open Reach.Examples (left p q cut)
open Specific.Tests (twin same)

def a33 := {p with what:={p.what with units:=33}}
def b17 := {q with what:={q.what with units:=17}}
def ledger : Record := {same with
  history:=[a33,b17],cut:=⟨9,1⟩
  pact:={same.pact with subjects:=[line twin.part (some false)]}
  law:={same.law with laws:=[],examined:=[({},.direct),({},.inferred)]}}
def g : Grounding :=
  ⟨.act,.express,[authority left.part.debt .objective .statute],
    ⟨201,.objective,cut,0,false,false,true⟩⟩
def src (xs : List Rule) (t := left) : Appendix :=
  {examined:=[(ref t,{},.nature)],laws:=xs.map (fun x => (ref t,{},x))}
def d51 : Rule := ⟨.direct,51,true⟩
def i52 : Rule := ⟨.inferred,52,true⟩
def n53 : Rule := ⟨.nature,53,false⟩
def read (a : Appendix) (d := ledger) (e := g) :=
  (Apart.evaluate d a left (some e)).map fun z =>
    (z.remaining,z.paid,z.report.reasons true,z.report.reasons false,z.report.ask,
      z.report.evidence,Reach.single left z)

theorem noPact :
    (query ledger (src [i52]) left) = none ∧
    (query ledger (src [i52]) twin).map Result.paid = some 17 ∧
    read (src [i52]) = some (2,33,[.rule .inferred 52],[],[],.yes,some (some ⟨42,31,33⟩)) ∧
    read (src [d51]) = some (2,33,[.rule .direct 51],[],[],.yes,some (some ⟨42,31,33⟩)) ∧
    read (src [n53]) = some (2,33,[],[.rule .nature 53],[],.no,some none) ∧
    read (src [i52,n53]) =
      some (2,33,[.rule .inferred 52],[.rule .nature 53],[],.conflict,none) := by
  repeat' first | apply And.intro | rfl

def changed := {ledger with pact:={ledger.pact with byP:=false,byQ:=false,effective:=⟨1,1⟩,subjects:=[]}}

theorem openOrMissing :
    read (src []) = some (2,33,[],[],[],.unknown,none) ∧
    read (src [i52] twin) = some (2,33,[],[],[.coverage .nature],.unknown,none) ∧
    read (src [i52]) {ledger with law:={ledger.law with wording:=false}} =
      some (2,33,[.rule .inferred 52],[],[.wording],.yes,none) ∧
    read (src [i52]) changed = read (src [i52]) ∧
    read {src [] with laws:=[(ref left,{untilTime:=some cut},i52)]} = read (src []) ∧
    read {src [] with laws:=[(ref left,{first:=some cut},i52)]} = read (src [i52]) := by
  repeat' first | apply And.intro | rfl

theorem limits :
    read (src [i52]) ledger {g with bases:=[]} = none ∧
    read (src [i52]) ledger {g with event:={g.event with key:=211}} = none ∧
    read (src [i52]) ledger {g with event:={g.event with occurred:=⟨9,2⟩}} = none ∧
    read (src [i52]) ledger {g with event:={g.event with occurred:=p.time}} = none ∧
    read (src [i52]) {ledger with history:=[a33,a33]} = none ∧
    read (src [i52]) {ledger with register:=[left,left]} = none ∧
    read (src [i52]) {ledger with pact:=same.pact} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.EndConsequences.Reach.Specific.Apart.Tests
