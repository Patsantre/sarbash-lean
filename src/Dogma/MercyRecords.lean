import Dogma.MercyTrials
import Dogma.Gain
set_option autoImplicit false
namespace Dogma.Mercy.Notice
open Forgiveness Tests

def excessAt (other : Nat) (atExpense : Bool) : Option Nat := do
  let (_,z) ← closeAt .final 4
  let x := money ⟨1,3⟩
  let t : Item Gain.Transfer := ⟨x.uid,x.deal,x.time,
    ⟨x.what.giver,x.what.recipient,1,x.what.units,z.received+other,atExpense⟩⟩
  (Gain.recover t).map Bond.units

theorem separateGround :
    excessAt 0 true=some 30 ∧ excessAt 10 true=some 20 ∧
    excessAt 30 true=none ∧ excessAt 0 false=none := by
  repeat' first | apply And.intro | rfl

namespace Files
def receipt : Moment := ⟨10,5⟩
def notice : File := ⟨⟨2,17,⟨8,0⟩,⟨7,3,2,false⟩⟩,some receipt,stamp 15,[]⟩
def supply := (Cession.Trials.claim 100000).b
def fine : Bond := {supply with key:=8,units:=12000}
def other : Bond := {supply with deal:=19,units:=25000}
def original : Case := ⟨supply,notice,100000,[]⟩



def secondary (granted : Bool) (b : Bond) :=
  if granted && b.deal==supply.deal &&
    (b.key==supply.key || b.key==fine.key) && b.debtor==supply.debtor && b.creditor==supply.creditor
  then 0 else b.units

def side (f : Finding) (b : Bond) := secondary (since .provisional f).isSome b

def allow (intact valid : Bool) :=
  let p := {Mercy.Trials.offer with key:=7,remission:=supply.units,id:=2,signed:=receipt,effectiveForm:=valid}
  let proof := {Mercy.Trials.outsider with decision:=2,impaired:= !intact}
  let f := {notice with message:={notice.message with
    what:={notice.message.what with harmsRights:=injury supply 2 proof}}}
  let c := stamp 20
  let gate := readAt .throughEnd supply f c
  let granted := agrees .contract {p with debtorYes:=gate==some (.discharged receipt)} supply c [proof]
  [granted.toNat,secondary granted supply,secondary granted fine,secondary granted other]

def alternatives (e : Evidence) (v : Bool) :=
  let xs := (e.options.map fun b => allow b v).eraseDups
  xs.map (fun x => (decide (1<xs.length)).toNat :: x)

theorem possible (e : Evidence) (v row) :
    row ∈ e.options.map (fun b => allow b v) ↔
    ∃ b, e.allows b=true ∧ row=(if b && v then [1,0,0,25000] else [0,100000,12000,25000]) := by
  have h (b : Bool) : allow b v=(if b && v then [1,0,0,25000] else [0,100000,12000,25000]) := by
    cases b <;> cases v <;> rfl
  simp only [List.mem_map,h,Evidence.option_iff]
  exact exists_congr (fun _ => and_congr Iff.rfl eq_comm)

theorem both :
    alternatives .unknown true=[[1,0,100000,12000,25000],[1,1,0,0,25000]] ∧
    alternatives .unknown false=[[0,0,100000,12000,25000]] ∧
    alternatives .conflict true=[] ∧ alternatives .no true=[[0,0,100000,12000,25000]] ∧
    alternatives .yes true=[[0,1,0,0,25000]] := by
  repeat' first | apply And.intro | rfl

def reply (d : Nat) (correct : Bool) : List (Item Rejection) :=
  if d=0 then [] else [⟨4,17,⟨d,7⟩,⟨2,2,if correct then 3 else 9⟩⟩]

def code : Finding → Nat
  | .pending _ => 1 | .discharged _ => 2 | .objected => 3 | _ => 0

def query (seen d : Nat) (ok : Bool) : Option (List Nat) := do
  let y := reply d ok
  let e ← issue .throughEnd .provisional original receipt ⟨11,0⟩
  let k := stamp seen
  let t ← issue .throughEnd .provisional {original with notice:={notice with mailed:=y}} receipt k
  let z ← revised .throughEnd .provisional ⟨original,⟨11,0⟩,e⟩ receipt k y
  if t.1=z.1 then
    some [code t.1,((since .provisional t.1).map Moment.day).getD 0,t.2.stillDue,
          side t.1 fine,e.2.stillDue,z.2.stillDue,side z.1 fine]
  else none

theorem repeated (s d k row) (h : query s d k=some row) :
    row[2]?=row[5]? ∧ row[3]?=row[6]? := by
  unfold query at h
  simp only [bind,Option.bind_eq_some] at h
  obtain ⟨x,_,y,a,z,u,f⟩ := h
  have m₂ := ((recheck ..).mp u).2.2
  change issue .throughEnd .provisional {original with notice:={notice with mailed:=reply d k}}
    receipt (stamp s)=some z at m₂
  have eq := Option.some.inj (a.symm.trans m₂)
  subst z
  rw [if_pos rfl,Option.some.injEq] at f
  subst row
  exact ⟨rfl,rfl⟩

theorem rounds :
    query 12 13 true=some [1,10,0,0,0,0,0] ∧
    query 13 13 true=some [3,0,100000,12000,0,100000,12000] ∧
    query 15 0 true=some [2,10,0,0,0,0,0] ∧
    query 20 15 true=some [3,0,100000,12000,0,100000,12000] ∧
    query 20 16 true=some [2,10,0,0,0,0,0] ∧
    query 20 15 false=some [2,10,0,0,0,0,0] := by
  repeat' first | apply And.intro | rfl
end Files
end Dogma.Mercy.Notice
