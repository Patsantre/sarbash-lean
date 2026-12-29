import Dogma.FutureSumTransfer
import Dogma.FutureArticleTests
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 23000
set_option synthInstance.maxSize 4200
namespace Dogma.Cession.Prospect.Named.General.Sums.Tests
open Prospect.Trials (injury ex wait8)
open Named.Tests (name matchIn note)

def clause (amount : Nat) (m:=Meaning.outstanding) (birth:=false) (d:=name)
    (v:=Choice.one) : Clause :=
  ⟨wait8,{d with quantity:=some amount},v,m,⟨11,if birth then 6 else 8⟩,if birth then .birth else .transfer,.future,.original⟩
def file (ps:=[ex 7 12]) (extra : List Sale:=[]) (c:=true) : Book :=
  ⟨injury::extra,ps,c⟩
def go (w : Clause) (j:=file) (x:=injury) (n:=63) :=
  (run w j x ⟨11,8⟩ ⟨11,9⟩ true .money n).map fun u =>
    (u.part.acquired.b.deal,u.part.acquired.b.units,u.part.prior.b.units)
def other (n:=63) :=
  let y := matchIn 18 5
  {y with right:={y.right with b:={y.right.b with units:=n}}}
def alt (n:=12) := {ex 7 n 15 with deal:=18}
def net := clause 51
def face := clause 63 .nominal
def prior := clause 63 .outstanding true
def also (t n : Nat) := {ex t n with uid:=88}
def here := some (17,51,0)

theorem instructions :
    go net=here ∧ go face=here ∧ go prior=here ∧ go (clause 51 .nominal)=none ∧
    go (clause 63)=none ∧ go (clause 51 .outstanding true)=none ∧
    go net (n:=20)=some (17,20,31) ∧ go net (n:=51)=here ∧
    go net (file [ex 7 12,also 9 15])=here ∧
    go {net with choice:=note 8}=here ∧ go {net with date:=⟨11,7⟩}=none ∧
    go {net with wording:={net.wording with quantity:=none,bands:=[(50,51)]}}=here := by
  repeat' first | apply And.intro | rfl

def by17 := {net with wording:={net.wording with deal:=some 17}}
theorem differentClaims :
    go net (file [ex 7 12] [other 51])=none ∧
    go by17 (file [ex 7 12] [other 51])=here ∧
    go net (file [ex 7 12] [other])=here ∧
    go net (file [alt] [other])=none ∧ go net (file [alt] [other]) other=some (18,51,0) ∧
    go net (file [ex 7 12] [injury])=none ∧
    go net (file [ex 7 12] [matchIn 18 9])=here ∧
    go net (file [ex 7 12] [] false)=none := by
  repeat' first | apply And.intro | rfl

def old (n : Nat) := {alt n with time:=⟨11,6⟩}
def both (n : Nat) := file [old n,also 7 12] [other]
theorem compete :
    go net (both 12)=none ∧ go net (both 13)=here ∧
    go net (file [old 13,ex 7 12] [other])=none ∧
    go net (file [old 13,also 7 12])=none ∧
    go net (file [ex 7 12 6])=none ∧
    go net (file [{ex 7 12 with what:={(ex 7 12).what with object:=.money 2}}])=none ∧
    go net (file [ex 6 12])=none ∧ go face (file [ex 8 12])=none ∧
    go net (file [ex 7 12,also 7 12])=none ∧
    go face (file [ex 7 63])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.Named.General.Sums.Tests
