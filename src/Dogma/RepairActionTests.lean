import Dogma.RepairAction
import Dogma.RepairOrderTests
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Actual
open Tests (c g hire own norm time)

def record (j : Job) : Item Commission := ⟨20,8,j.start,mandate j⟩
def u (i : Nat) := Moment.mk 7 i
def result (j : Job) : Item Completion :=
  ⟨22,8,u 0,⟨10,worker j,3,j.item,1,false,true,true⟩⟩
def ask (e : Item Commission) (t:=u 0) := opened norm c hire g e t
def e := record hire
def z := result hire
def hired (a : Item Completion) (t:=u 0) := completed norm .finishWork c hire g e a t
def bySelf (r : Rule) (d : When) := completed r d c own g (record own) (result own) (u 0)

theorem order :
    ask e (time 1)=false ∧ ask e (time 2)=true ∧
    ask {e with deal:=4}=false ∧ ask {e with time:=time 3}=false ∧
    ask {e with what:={e.what with signedOrBegun:=false}}=false ∧
    ask {e with what:={e.what with contractor:=3}}=false ∧
    ask {e with what:={e.what with customer:=2}}=false ∧
    ask {e with what:={e.what with job:=11}}=false ∧
    ask {e with what:={e.what with original:=8}}=false ∧
    ask {e with what:={e.what with duty:=8}}=false ∧
    ask {e with what:={e.what with object:=.service 1}}=false ∧
    ask {e with what:={e.what with quantity:=2}}=false ∧
    ask {e with what:={e.what with total:=79}}=false ∧
    ask {e with what:={e.what with money:=2}}=false := by
  repeat' first | apply And.intro | rfl

theorem acts :
    hired z (time 2)=false ∧ hired z=true ∧
    hired {z with deal:=9}=false ∧ hired {z with uid:=20}=false ∧
    hired {z with time:=time 2}=false ∧
    hired {z with what:={z.what with worker:=2}}=false ∧
    hired {z with what:={z.what with forWhom:=4}}=false ∧
    hired {z with what:={z.what with quantity:=2}}=false ∧
    hired {z with what:={z.what with fit:=false}}=false ∧
    hired {z with what:={z.what with accepted:=false}}=false ∧
    bySelf norm .finishWork=true ∧ bySelf (.text .both) .beginWork=true ∧
    bySelf (.text .both) .finishWork=false := by
  repeat' first | apply And.intro | rfl

def product (k l : Title) (m n : Bool) :=
  let s := Subject.give 1 k true m
  let job := {hire with item:=s}
  let f := {c with q:={c.q with debt:=Cases.part,agreed:=s}}
  let h := result job
  completed norm .beginWork f job {g with item:=s} (record job)
    {h with what:={h.what with made:=n,subject:=.give 1 l true m}} (u 0)

theorem same :
    product .owner .owner true true=true ∧ product .owner .owner true false=false ∧
    product .economic .economic true true=true ∧
    product .operational .economic true true=false ∧
    product .operational .operational true true=true ∧
    product .loan .loan false false=true ∧
    product .rent .rent false false=true ∧ product .rent .loan false false=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Actual
