import Dogma.DefenceTimeFile
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Plural.Defence.PersonalTime.Tests
open Passive.Trials (flat moneyIn)
def motion (day : Nat) : Suit := ⟨11,17,⟨day,1⟩,⟨flat,20,60⟩⟩
def extension (p := 11) (date : Moment := ⟨5,1⟩) : Mark :=
  ⟨12,17,date,⟨house,20,p,.yes,⟨8,1⟩⟩⟩
def submit (p day : Nat) (u := 10) : Filing := ⟨p+10,17,⟨day,2⟩,⟨motion day,p,u⟩⟩
def folder (a : Option Mark := some extension) (day := 6) (n := 40) : FileAt :=
  ⟨motion day,⟨5,2⟩,a,[moneyIn 1 10 n],[submit 10 day 10,submit 11 day 11],
    ⟨day,3⟩,some ⟨day,3⟩⟩
def hear (f : FileAt) (p : Person) := (examine f p).map fun z =>
  (z.own,z.filed,z.resisted,z.withinAmount)
def pair (f := folder) := (hear f 10,hear f 11)
def first := some (true,true,true,true)
def second := some (false,true,false,true)

theorem oneOnly :
    pair= (first,second) ∧ pair (folder (some (extension 10)))=(second,first) ∧
    pair (folder none)=(first,first) ∧ pair (folder (some extension) 8)=(first,first) ∧
    pair (folder (some extension) 4)=(second,second) ∧
    pair (folder (some extension) 6 41)=(some (true,true,true,false),some (false,true,false,false)) ∧
    pair {folder with uses:=[]}=(some (true,false,false,true),some (false,false,false,true)) ∧
    pair {folder with uses:=[submit 11 6 10]}=pair {folder with uses:=[]} := by
  repeat' first | apply And.intro | rfl

theorem limits :
    pair (folder (some {extension with deal:=18}))=(first,first) ∧
    pair (folder (some {extension with what:={extension.what with holder:=21}}))=(first,first) ∧
    pair (folder (some {extension with what:={extension.what with effective:=.no}}))=(first,first) ∧
    pair (folder (some {extension with what:={extension.what with effective:=.unknown}}))=(first,none) ∧
    pair (folder (some {extension with what:={extension.what with extended:=⟨5,2⟩}}))=(first,none) ∧
    pair (folder (some (extension 11 ⟨5,2⟩)))=(first,none) ∧
    pair (folder (some (extension 11 ⟨5,3⟩)))=(first,first) ∧
    pair (folder (some (extension 11 ⟨6,1⟩)))=(first,none) ∧
    pair {folder with complete:=none}=(none,none) ∧
    pair {folder with uses:=[{submit 10 6 10 with uid:=12}]}=(none,none) ∧
    pair {folder with steps:=[{moneyIn 1 10 40 with time:=⟨6,1⟩}]}=(none,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Defence.PersonalTime.Tests
