import Dogma.WaitCommon
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 2300000
namespace Dogma.Cession.Mail.WithoutLetter.Common.Tests
open Outcomes Bank.Remainder


def m : Move := ⟨101,61,41,11,21,31,⟨3,1⟩⟩
def debt (n : Nat) : Right :=
  ⟨⟨41,61,71,.agreement,11,21,.doAct,.money 9,n⟩,.ordinary,⟨⟨5,0⟩,none,none⟩⟩
def first : Moment := ⟨7,1⟩
def post : Moment := ⟨7,2⟩
def cut : Moment := ⟨7,3⟩
def later : Moment := ⟨7,4⟩
def notice (p : Person) (t : Moment) : Letter := ⟨m,p,11,31,true,true,⟨4,1⟩,some t⟩
def fresh := notice 31 post
def former := notice 21 post
def note : Paper := ⟨m,11,21,.confirmation,true,cut⟩
def series (obj : Object) (n : Nat) (ls : List Letter) : WithoutLetter.Case :=
  ⟨{debt 73 with b:={(debt 73).b with object:=obj}},⟨.writing,ls,[]⟩,cut,
    [⟨101,61,m.date,.pass m (.agreement ⟨21,31,true,true,73⟩) true⟩,
     ⟨104,61,post,.pay ⟨41,11,21,obj,n⟩⟩],.yes⟩
def goods := series (.thing 8) 19 [fresh]
def allGoods := series (.thing 8) 73 [fresh]

def key (d : Defence) := some (Common.Reply.mk m 11 31 (.thing 8) true d)
def pending := key (.decided true (some .mayAsk))
def cleared := key (.decided false (some .alreadyShown))
def withProof (p : Paper) := {goods with mail:={goods.mail with evidence:=[p]}}
def balances (q : Case) :=
  (alternatives q.right q.mail q.date q.moves).map fun r =>
    r.map fun u => (u.state.current.b.units,u.state.toHolder,u.state.toOthers,u.state.ineffective)

theorem same :
    balances goods = [some (54,0,19,0),some (73,0,0,19)] ∧
    WithoutLetter.inspect goods = none ∧
    Common.read goods = pending ∧
    Common.read (series (.thing 8) 19 [notice 31 first]) = pending ∧
    Common.read (series (.thing 8) 19 [notice 31 cut]) = pending ∧
    Common.read {goods with inventory:=.unknown} = none ∧
    Common.read (series (.thing 8) 19 [former]) = key (.decided false (some .excluded)) ∧
    Common.read (series (.thing 8) 19 []) = key (.decided true none) := by
  repeat' first | apply And.intro | rfl

theorem distinct :
    balances allGoods = [some (0,0,73,0),some (73,0,0,73)] ∧
    Common.read allGoods = none ∧
    Common.read (series (.thing 8) 73 [notice 31 first]) = pending ∧
    Common.read (series (.thing 8) 73 [notice 31 cut]) = key .settled ∧
    Common.read (series (.money 9) 19 [fresh]) =
      some ⟨m,11,31,.money 9,true,.decided true (some .mayAsk)⟩ := by
  repeat' first | apply And.intro | rfl

theorem papers :
    Common.read (withProof note) = cleared ∧
    Common.read (withProof {note with offered:=.contract}) = cleared ∧
    Common.read (withProof {note with signer:=31}) = pending ∧
    Common.read (withProof {note with arrived:=later}) = pending ∧
    Common.read (withProof {note with about:={m with id:=102}}) = pending ∧
    Common.read (withProof {note with toParty:=12}) = pending ∧
    Common.read (withProof {note with offered:=.contract,establishes:=false}) = pending := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.WithoutLetter.Common.Tests
