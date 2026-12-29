import Dogma.FormerPortionRecord
import Dogma.FormerPeriodTests

set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period.Portions.Trials
open Period.Tests (people file sign)

def fee (cap := 99) (mode := Measure.gross) (principal0 := 80) (rate := 25) : Agreement :=
  ⟨{file 45 cap with first:=⟨71,1,⟨principal0,rate,45⟩⟩},35,.interest,mode⟩
def more : Edit := ⟨⟨people,⟨72,25,⟨100,30,45⟩⟩,false,false,none⟩,35,none⟩
def assent (e : Evidence) : Edit := ⟨sign more.row e 25 25,35,some 35⟩
def one (a : Agreement) (x : Edit) :=
  ((joint a [x]).1.map (fun t => t.value .both),
    (joint a [x]).2.map (fun z => (z.basis.edition.key,z.room,z.limit (book a))))
def old (c : Cover) := {book fee with cover:=c}



theorem recovered :
    (∀ c, (decideTerms (old c) [more]).map (fun z => z.limit (old c)) ≠ [20000]) ∧
    one (former (old .principal)) more = (some 130000,[(71,80000,80000)]) ∧
    one (former (old .both)) more = (some 130000,[(71,100000,99000)]) ∧
    one fee more = (some 130000,[(71,20000,20000)]) ∧
    one (fee 99 .gross 100 20) more = (some 130000,[(71,20000,20000)]) ∧
    one fee (assent .yes) = (some 130000,[(72,30000,30000)]) ∧
    one fee (assent .no) = (some 130000,[(71,20000,20000)]) ∧
    one fee (assent .unknown) = (some 130000,[(71,20000,20000),(72,30000,30000)]) ∧
    one fee (assent .conflict) = (some 130000,[]) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro c
  cases c <;> decide

def harm := {more with row:={more.row with otherHarm:=true}}
def foreign := {more with row:={more.row with link:={people with creditor:=21}}}
def alien : Edit :=
  let ref := sign more.row .yes 25 25
  ⟨{ref with letter:=ref.letter.map (fun w => {w with link:={people with creditor:=21}})},
    35,some 35⟩

theorem ceiling :
    one (fee 15) more = (some 130000,[(71,20000,15000)]) ∧
    one (fee 15 .afterLimit) more = (some 130000,[(72,30000,15000)]) ∧
    one (fee 15 .afterLimit) harm = (some 130000,[(71,20000,15000)]) ∧
    one (fee 20 .afterLimit) more = (some 130000,[(72,30000,20000)]) ∧
    one (fee 21 .afterLimit) more = (some 130000,[(71,20000,20000)]) ∧
    one fee foreign = (none,[]) ∧
    one fee alien = (some 130000,[]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



def lower : Edit := ⟨⟨people,⟨72,25,⟨80,25,45⟩⟩,false,false,none⟩,36,none⟩
def nextEdit := {more with row:={more.row with version:={more.row.version with key:=73,day:=35}}}

theorem twoSteps :
    principal fee [lower,nextEdit]=some nextEdit.text ∧
    answers fee [lower,nextEdit]=[⟨nextEdit.text,lower.text,18000⟩] ∧
    answers fee [nextEdit,lower]=[] ∧ principal fee [nextEdit,lower]=none ∧
    principal fee [more,more]=none ∧ answers fee [more,more]=[] ∧
    answers fee [lower,alien]=[] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Dogma.Personal.Amend.FormerRate.Period.Portions.Trials
