import Dogma.FutureQuota
import Dogma.FactoryPrice
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Prospect.Trials
def signedFirst := {first with born:=instant}
def revised (deal pos : Nat) := {another with born:=⟨10,pos⟩,right:={another.right with
  b:={another.right.b with deal:=deal,key:=7,units:=11}}}
def atOnce (xs : List Sale) (d := bySale) (v := Choice.one) :=
  (current now d (signedFirst::xs) signedFirst v instant ⟨11,0⟩ true true).map
    fun u => (u.atStart.party,u.acquired.party,u.acquired.date,u.part.acquired.b.units)
def full := some (3,6,instant,100)
theorem futureNumber :
    atOnce []=full ∧ atOnce [revised 17 3]=full ∧ atOnce [revised 17 2]=none ∧
    atOnce [revised 18 2]=full ∧ atOnce [revised 18 2] group .each=full ∧
    atOnce [revised 18 2] group .one=none ∧
    atOnce [revised 18 2] group (confirmed 10 11)=none ∧
    atOnce [revised 18 2] bySale (confirmed 10 11)=full ∧
    atOnce [revised 18 2] bySale (confirmed 10 12)=none ∧
    atOnce [revised 18 2] bySale (.byEntry 7 ⟨10,3⟩ ⟨10,4⟩)=none ∧
    atOnce [revised 18 2] bySale (.byEntry 7 ⟨10,2⟩ ⟨10,4⟩)=full ∧
    (indexed now bySale [signedFirst,revised 17 3] signedFirst .one instant ⟨11,0⟩ true true)=none := by
  repeat' first | apply And.intro | rfl
def injury := {first with born:=⟨11,6⟩,right:={first.right with
  b:={first.right.b with units:=63,basis:=.injury}}}
def compensation := {bySale with ground:=some .injury}
def ex (pos n : Nat) (payer := 2) : Item Delivery := ⟨87,17,⟨11,pos⟩,⟨7,payer,3,.money 1,n⟩⟩
def partAt (pos n : Nat) (ps : Live.Payments := []) (a := now)
    (d := compensation) (c:=true) :=
  (Live.quota a d [injury] injury .one ⟨11,pos⟩ ⟨11,9⟩ true c ps n).map fun u =>
    (u.acquired.date.pos,u.part.prior.b.units,u.part.acquired.b.units,
      u.part.acquired.b.basis,u.part.acquired.b.creditor,u.part.acquired.b.debtor)
def wait8 := {now with waitUntil:=some ⟨11,8⟩}
theorem receivedPart :
    partAt 5 63=none ∧ partAt 6 63=some (6,0,63,.injury,6,2) ∧
    partAt 6 20=some (6,43,20,.injury,6,2) ∧ partAt 6 0=none ∧
    partAt 6 63 [] now trading=none ∧ partAt 6 63 [] now compensation false=none ∧
    partAt 6 63 [ex 7 18] wait8=none ∧
    partAt 8 63 [ex 7 18] wait8=some (8,0,45,.injury,6,2) ∧
    partAt 8 29 [ex 7 18] wait8=some (8,16,29,.injury,6,2) ∧
    partAt 8 29 [ex 8 18] wait8=none ∧ partAt 8 29 [ex 7 18 9] wait8=none ∧
    partAt 8 29 [ex 7 63] wait8=none ∧
    partAt 8 29 [ex 9 18] wait8=some (8,34,29,.injury,6,2) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Trials
