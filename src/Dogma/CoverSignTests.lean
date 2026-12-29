import Dogma.CoverSign
set_option autoImplicit false
namespace Dogma.Redress.Release.Sign.Tests
open Court.Missing (order file)
def pos (n : Nat) := Moment.mk 2 n
def d : Injury.Replace.NewDeal :=
  ⟨1,5,31,7,7,.thing 9,.thing 10,pos 2,pos 3,.yes,.yes,1,1,111⟩
def note : Refusal := ⟨7,7,1,0,pos 4,false,true⟩
def ask : Inquiry := ⟨⟨order.lot,order.due,[],[]⟩,1,file.incident.event,d,true,.yes,none⟩
def given := {ask with letter:=some note}
def result (x : Inquiry) (n := 4) := read .indication x (pos n)
def positive := (Evidence.yes,false,[(true,false)])

theorem send :
    result ask 2=(.unknown,false,[(false,false),(true,false)]) ∧
    result ask 3=positive ∧
    result given 3=positive ∧
    result given 4=(.yes,true,[(true,true)]) ∧
    read .automatic ask (pos 3)=(.yes,false,[(true,true)]) ∧
    result {given with letter:=some {note with byWhom:=5}}=positive ∧
    result {given with letter:=some {note with received:=pos 1}}=positive ∧
    result {given with letter:=some {note with toWhom:=1}}=positive ∧
    result {given with letter:=some {note with lossByDelay:=false}}=positive ∧
    result {given with causal:=.unknown}=positive := by
  repeat' first | apply And.intro | rfl

def sign (alt : Injury.Replace.NewDeal) := reason {ask with d:=alt} (pos 4)
theorem proof :
    sign {d with comparable:=.unknown}=.unknown ∧
    sign {d with replaces:=.conflict}=.conflict ∧
    sign {d with replaces:=.no}=.no ∧
    sign {d with qty:=2}=.no ∧
    sign {d with product:=.work 10}=.no ∧
    sign {d with victim:=2}=.no ∧
    sign {d with before:=.thing 11}=.no ∧
    sign {d with agreed:=pos 1}=.no ∧
    sign {d with source:=6}=.no ∧
    sign {d with oldDeal:=6}=.no ∧
    reason {ask with signed:=false} (pos 4)=.no ∧
    reason {ask with c:={ask.c with stops:=[(⟨0,1⟩,pos 1)]}} (pos 4)=.no := by
  repeat' first | apply And.intro | rfl

def byDate (x : Inquiry) (t : Moment) := read .automatic x t

theorem time :
    byDate given ⟨1,2⟩=(.no,false,[(false,false)]) ∧
    byDate given ⟨1,9⟩=(.no,false,[(false,false)]) ∧
    byDate given (pos 1)=(.no,false,[(false,false)]) ∧
    byDate given (pos 2)=(.unknown,false,[(false,false),(true,true)]) ∧
    byDate given (pos 3)=(.yes,false,[(true,true)]) ∧
    byDate given (pos 4)=(.yes,true,[(true,true)]) ∧
    byDate {given with d:={d with agreed:=pos 5,known:=pos 6}} (pos 4)=
      (.no,false,[(false,false)]) ∧
    byDate {given with d:={d with agreed:=pos 1}} (pos 2)=
      (.no,false,[(false,false)]) := by
  repeat' first | apply And.intro | rfl

def early := {given with miss:=⟨1,3⟩,d:={d with agreed:=⟨1,4⟩,known:=⟨1,6⟩}}
def delayed (u : Moment) := {given with c:={given.c with stops:=[(⟨0,1⟩,u)]}}
def obstacle (u v : Moment) := {given with c:={given.c with
  barriers:=[⟨given.c.debt,⟨0,1⟩,u,v,true,false⟩]}}
def out (q : Inquiry) := byDate q (pos 2)
def absent := (Evidence.no,false,[(false,false)])

theorem past :
    byDate early ⟨1,5⟩=absent ∧ byDate early ⟨1,6⟩=absent ∧
    out (delayed (pos 1))=absent ∧ out (delayed (pos 2))=absent ∧
    out (obstacle (pos 1) (pos 2))=absent ∧
    out (obstacle (pos 2) (pos 3))=absent ∧
    out {given with d:={d with oldDeal:=15}}=absent ∧
    out {given with d:={d with seller:=given.c.debt.debtor}}=absent ∧
    out (obstacle (pos 3) (pos 4))=(.unknown,false,[(false,false),(true,true)]) ∧
    out given=(.unknown,false,[(false,false),(true,true)]) ∧
    byDate given (pos 3)=(.yes,false,[(true,true)]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Sign.Tests
