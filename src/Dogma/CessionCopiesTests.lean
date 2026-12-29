import Dogma.CessionCopies
set_option autoImplicit false
namespace Dogma.Cession.Materials.Form.Tests
open Cession.Trials (m claim)
open Mail.Trials (u endDay)
def say (p : Person) : Act := ⟨m,p,31,.copy,⟨5,0⟩,true⟩
def bothSigns : Clause := ⟨31,.copy,true,[say 3,say 6]⟩
def ask (q : Clause) (rows := [sheet 3]) (full := true) (v := true) :=
  listAt (claim 100) m ⟨3,6,true,v,100⟩ endDay true full q [doc,info] rows

theorem deal :
    ask bothSigns=some [info] ∧ ask bothSigns [sheet 0]=some [info] ∧ ask bothSigns [sheet 3,dataRow]=some [] ∧
    ask {bothSigns with signed:=[]}=some [doc,info] ∧
    ask {bothSigns with signed:=[say 3]}=some [doc,info] ∧
    ask {bothSigns with signed:=[say 3,say 3]}=some [doc,info] ∧
    ask {bothSigns with signed:=[say 3,{say 6 with transfer:=u}]}=some [doc,info] ∧
    ask {bothSigns with signed:=[say 3,{say 6 with medium:=.original}]}=some [doc,info] ∧
    ask {bothSigns with signed:=[say 3,{say 6 with atTime:=⟨5,2⟩}]}=some [doc,info] ∧
    ask {bothSigns with permitted:=false}=some [doc,info] ∧
    ask {bothSigns with signed:=[]} [sheet 0,dataRow]=some [] ∧
    ask bothSigns [sheet 3] false=none ∧ ask bothSigns [sheet 3] true false=none := by
  repeat' first | apply And.intro | rfl

theorem separated :
    ask bothSigns [dataRow]=some [⟨.document 31,[.copy,.original]⟩] ∧
    ask bothSigns [sheet 3,{dataRow with toParty:=2}]=some [info] ∧
    ask bothSigns [{sheet 3 with toParty:=2},dataRow]=some [⟨.document 31,[.copy,.original]⟩] ∧
    ask bothSigns [sheet 3,{dataRow with received:=none}]=some [info] ∧
    ask bothSigns [sheet 3,dataRow]=some [] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Materials.Form.Tests
