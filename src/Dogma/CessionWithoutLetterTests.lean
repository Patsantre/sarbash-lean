import Dogma.CessionWithoutLetter
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Dogma.Cession.Mail.WithoutLetter.Tests
open Cession.Trials (claim m)
open Mail.Trials (changeOf inbox letter payAt u)

def due : Moment := ⟨9,0⟩
def initial : Right := {claim 80 with terms:=⟨due,none,none⟩}
def old := {letter m 3 7 1 with sent:=⟨6,1⟩}
def new := {old with fromParty:=6}
def doc : Paper := ⟨m,2,6,.contract,true,⟨7,3⟩⟩
def conf := {doc with offered:=.confirmation,signer:=3}
def file (ls : List Letter := []) (ps : List Paper := []) (t := due)
    (es : List (Item Action) := []) (v := Reading.writing) : Case :=
  ⟨initial,inbox ls v ps,t,changeOf m 80::es,.yes⟩

def see (q : Case) :=
  (inspect q).map fun y =>
    (y.course.current.b.creditor,y.course.current.b.units,y.mayWithhold,
      y.dateReached,y.onLetter.map (·.byAuthor))

theorem noLetter :
    wait (inbox []) due m=false ∧
    Demand.inspectFile initial (inbox []) due [changeOf m 80] true=none ∧
    see (file [])=some (6,80,true,true,none) ∧
    see (file [new])=some (6,80,true,true,some .mayAsk) ∧
    see (file [old])=some (6,80,false,true,some .excluded) ∧
    see (file [old,new])=some (6,80,false,true,some .excluded) ∧
    see (file [] [doc] ⟨7,2⟩)=some (6,80,true,false,none) ∧
    see (file [] [doc] ⟨7,3⟩)=some (6,80,false,false,none) ∧
    see (file [new] [doc])=some (6,80,false,true,some .alreadyShown) ∧
    see (file [] [conf])=some (6,80,false,true,none) ∧
    see (file [] [{conf with signer:=6}])=some (6,80,true,true,none) := by
  repeat' first | apply And.intro | rfl

theorem proofAndPayment :
    see (file [] [{doc with establishes:=false}])=some (6,80,true,true,none) ∧
    see (file [] [{doc with about:=u}])=some (6,80,true,true,none) ∧
    see (file [] [{doc with toParty:=4}])=some (6,80,true,true,none) ∧
    see (file [] [{doc with offered:=.other}])=some (6,80,false,true,none) ∧
    see (file [] [] due [payAt 44 6 25 8 1])=some (6,55,true,true,none) ∧
    see (file [] [] due [payAt 44 3 25 8 1])=some (6,55,true,true,none) ∧
    see (file [new] [] due [payAt 44 3 25 8 1])=some (6,80,true,true,some .mayAsk) ∧
    see (file [] [] due [payAt 44 6 80 8 1])=none := by
  repeat' first | apply And.intro | rfl

def oral := {old with written:=false}
def second := changeOf u 80
def previous := {letter u 6 8 2 with sent:=⟨7,2⟩}

theorem boundaries :
    see (file [old] [doc] due [second])=some (7,80,true,true,none) ∧
    see (file [old,previous] [] due [second])=some (7,80,false,true,some .excluded) ∧
    see (file [oral])=some (6,80,true,true,none) ∧
    see (file [oral] [] due [] .oralAlso)=some (6,80,false,true,some .excluded) ∧
    see (file [{old with reached:=some ⟨5,3⟩}])=none ∧
    see (file [{old with reached:=some ⟨9,1⟩}])=some (6,80,true,true,none) ∧
    see {file [] with inventory:=.unknown}=none ∧
    see {file [] with moves:=[changeOf m 30]}=none ∧
    see {file [] with moves:=[]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.WithoutLetter.Tests
