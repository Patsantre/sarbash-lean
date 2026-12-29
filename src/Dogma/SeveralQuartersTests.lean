import Dogma.SeveralQuartersTotal
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 9000
namespace Dogma.Personal.Team.Book.Quarters.Tests
open Account.Tests (line)
def bare (v : Change) : File :=
  ⟨Cases.quarters.header.debt,25,[2,3,4,5].map (fun i => ⟨76+i,i,v⟩),[],⟨4,0⟩,[],⟨4,9⟩,true⟩
def signed (v : Change) :=
  let f := bare v
  let signatures := f.entries.bind fun a =>
    let i := a.surety
    [Item.mk (2*i) 11 ⟨1,2*i⟩ (1,draft f a),Item.mk (2*i+1) 11 ⟨1,2*i+1⟩ (i,draft f a)]
  {f with signs:=signatures}
def file := signed .silent
def eachOne (f : File) (r : Rule) := (names f).map fun p => request f r [p]
def paid25 := {file with payments:=[line 1 2 2 25]}

def all (f : File) (r : Rule) := request f r (names f)
def missing := {file with signs:=file.signs.drop 1}
def splitPerson := {file with signs:=file.signs.take 7}
def collision := {file with entries:=file.entries.map (fun (a : Term) => {a with number:=78})}
def changed := {file with debt:={file.debt with key:=8}}

theorem separate :
    Edition.quote Cases.quarters file.signs file.opened none (names file) (fun _ => 0)=none ∧
    eachOne file .each=[some 25,some 25,some 25,some 25] ∧
    eachOne file (.overlap 2)=eachOne file .each ∧
    all file .each=some 100 ∧ all file (.overlap 2)=some 25 ∧
    request file .each [2,2,2,2]=some 25 ∧
    request file .each [0,2]=some 100 ∧ request file .each [5,3]=some 50 ∧
    request file .each [1]=none := by
  repeat' first | apply And.intro | rfl

theorem after :
    actual paid25=25 ∧
    eachOne paid25 .each=[some 0,some 25,some 25,some 25] ∧
    eachOne paid25 (.overlap 2)=[some 0,some 0,some 0,some 0] ∧
    all paid25 .each=some 75 ∧ all paid25 (.overlap 2)=some 0 ∧
    request paid25 (.overlap 2) [0]=some 75 ∧
    all {paid25 with payments:=[line 1 2 2 25,line 2 3 2 1]} (.overlap 2)=none ∧
    all {file with payments:=[line 1 2 2 25 false]} .each=some 100 ∧
    all {file with payments:=[line 1 2 2 25,line 1 2 2 25]} .each=none := by
  repeat' first | apply And.intro | rfl

theorem documents :
    all (signed (.common 2)) .each=none ∧
    all (signed (.common 2)) (.overlap 2)=some 25 ∧
    all (signed (.common 2)) (.overlap 3)=none ∧
    all (signed .other) .each=none ∧ all changed .each=none ∧ all missing .each=none ∧
    all splitPerson .each=none ∧ all collision .each=none ∧
    all {file with complete:=false} .each=none ∧
    all {file with opened:=⟨1,10⟩} .each=none ∧
    all {file with opened:=⟨1,11⟩} .each=some 100 := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Team.Book.Quarters.Tests
