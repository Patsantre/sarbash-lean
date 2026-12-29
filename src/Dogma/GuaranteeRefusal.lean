import Dogma.GuaranteeHold



set_option autoImplicit false
namespace Dogma.Guarantee.Pause
inductive Reason where | request | annex | late deriving DecidableEq, Repr
structure Defects where
  improper : Bool
  missing : Bool
  deadline : Moment
  presented : Moment
def why (d : Defects) : Reason → Bool
  | .request => d.improper
  | .annex => d.missing
  | .late => d.deadline.earlier d.presented
def refusal (d : Defects) := [Reason.request,.annex,.late].filter (why d)
theorem cause (d r) : r ∈ refusal d ↔ why d r=true := by
  cases r <;> simp [refusal,List.mem_filter]
theorem narrow (d) : refusal d=[] ↔
    d.improper=false ∧ d.missing=false ∧ d.deadline.earlier d.presented=false := by
  unfold refusal
  cases a : d.improper <;> cases b : d.missing <;> cases e : d.deadline.earlier d.presented <;>
    simp [List.filter,why,a,b,e]

inductive Force where | command | power deriving DecidableEq, Repr
def mustRefuse (d : Defects) (v : Force) := v==Force.command && !(refusal d).isEmpty
inductive Effect where | submitted | extinguished deriving DecidableEq, Repr
inductive Closure where | discovered | forfeited deriving DecidableEq, Repr
inductive Result where
  | wait | ceased | refused | missed | paid | pay (balance : Nat)
  deriving DecidableEq, Repr
structure EndCase where
  defects : Defects
  checkBy : Moment
  reasonKnown : Moment
  untilTime : Moment
  amount : Nat
  received : Nat

def after (x : EndCase) (t : Moment) (v : Effect) (u : Closure) :=
  if t.earlier x.untilTime then Result.wait
  else if !(refusal x.defects).isEmpty then
    if x.reasonKnown.through t && (u==Closure.discovered || x.reasonKnown.through x.checkBy)
    then .refused else .missed
  else if v==Effect.extinguished && x.defects.deadline.earlier t then .ceased
  else if x.received<x.amount then .pay (x.amount-x.received) else .paid

theorem pay_iff (x t v u n) :
    after x t v u=.pay n ↔
      t.earlier x.untilTime=false ∧ refusal x.defects=[] ∧
      (v=.submitted ∨ x.defects.deadline.earlier t=false) ∧
      x.received<x.amount ∧ n=x.amount-x.received := by
  cases v <;> cases r : refusal x.defects <;>
    cases a : t.earlier x.untilTime <;> cases d : x.defects.deadline.earlier t <;>
    simp [after,r,a,d,List.isEmpty] <;> split <;> simp <;> omega

def timely : Defects := ⟨false,false,⟨10,9⟩,⟨9,1⟩⟩
def short : EndCase := ⟨timely,⟨14,9⟩,⟨9,1⟩,⟨11,1⟩,100,0⟩
def defect : EndCase := ⟨⟨false,true,⟨20,0⟩,⟨0,1⟩⟩,⟨5,9⟩,⟨8,1⟩,⟨8,1⟩,100,0⟩

theorem ending :
    after short ⟨11,1⟩ .submitted .discovered=.pay 100 ∧
    after short ⟨11,1⟩ .extinguished .discovered=.ceased ∧
    after {short with untilTime:=⟨10,1⟩} ⟨10,1⟩ .extinguished .discovered=.pay 100 ∧
    after {short with received:=40} ⟨11,1⟩ .submitted .discovered=.pay 60 ∧
    after short ⟨11,0⟩ .submitted .discovered=.wait ∧
    after defect ⟨8,1⟩ .submitted .discovered=.refused ∧
    after defect ⟨8,1⟩ .submitted .forfeited=.missed ∧
    after {defect with reasonKnown:=⟨5,2⟩} ⟨8,1⟩ .submitted .forfeited=.refused ∧
    mustRefuse defect.defects .command=true ∧ mustRefuse defect.defects .power=false ∧
    refusal {defect.defects with deadline:=⟨0,0⟩}=[.annex,.late] := by
  repeat' first | apply And.intro | rfl

def filing (last : Nat) (missing : Bool) : Defects := ⟨false,missing,⟨33,last⟩,⟨33,5⟩⟩
def priorRefusal (last act hold : Nat) :=
  let d := filing last (act==0)
  let r := !(refusal d).isEmpty
  [if r then 3 else if hold=1 then 2 else 1,(why d .late).toNat,(why d .annex).toNat,if r then 0 else 17]


def inResponse (d : Defects) (arrival : Moment) (s : Suspension) :=
  d.presented.through arrival && arrival.earlier s.start && granted .enumerated .now s
theorem inResponse_iff (d a s) : inResponse d a s=true ↔
    d.presented.through a=true ∧ a.earlier s.start=true ∧
    support .enumerated .now s.start s.grounds=.yes ∧ 0<s.duration ∧ s.duration≤7 := by
  simp [inResponse,granted,and_assoc]
def laterHold := {pause with start:=⟨33,6⟩}
theorem ordering :
    inResponse (filing 5 false) ⟨33,5⟩ pause=false ∧
    inResponse (filing 5 false) ⟨33,5⟩ laterHold=true ∧
    inResponse (filing 5 false) ⟨33,6⟩ laterHold=false ∧
    inResponse (filing 5 false) ⟨33,4⟩ laterHold=false := by
  repeat' first | apply And.intro | rfl

def resolved (paid : Nat) (last cut : Nat) :=
  let d := filing last false
  if !inResponse d d.presented laterHold then [] else
  let x := EndCase.mk d ⟨38,9⟩ laterHold.start (resume laterHold) 17 paid
  match after x ⟨cut,0⟩ .submitted .discovered with
  | .wait => if (refusal d).isEmpty then [2,0,17] else [3,0,0]
  | .refused => [3,0,0]
  | .pay n => [5,n,0]
  | .paid => [0,0,0]
  | _ => []
def priorEnd (cut paid last : Nat) :=
  let before := resolved 0 last cut
  let counted := resolved paid last cut
  if cut=41 ∧ counted≠before then [counted,before] else [counted]
theorem receipt :
    priorEnd 40 9 5=[[2,0,17]] ∧ priorEnd 41 9 5=[[5,8,0],[5,17,0]] ∧
    priorEnd 42 9 5=[[5,8,0]] ∧ priorEnd 42 18 5=[[0,0,0]] ∧
    priorEnd 41 9 4=[[3,0,0]] ∧ priorRefusal 4 0 1=[3,1,1,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause
