import Dogma.CessionMailBridge
set_option autoImplicit false
namespace Dogma.Cession.Materials
open Obligations.ClaimTransfer Cession.Archive
inductive Source where
  | transaction
  | surety
  | statutory (provider : Option Person)
  deriving Repr, DecidableEq
inductive Reading where | textual | byPurpose
  deriving Repr, DecidableEq

def provider (v : Reading) (m : Move) : Source → Option Person
  | .transaction | .surety => some m.old
  | .statutory (some p) => some p
  | .statutory none => if v = .byPurpose then some m.old else none

theorem broad (v : Reading) (m : Move) :
    provider v m (.statutory none) = some m.old ↔ v = .byPurpose := by
  cases v <;> simp [provider]

abbrev Need := Requirement Key


structure Row extends Handover Key Person where
  transfer : Move

def Row.delivers (r : Row) (m : Move) (p : Person) (n : Need) (t : Moment) :=
  r.transfer==m && r.toHandover.fulfils (proposal m (.agreement true true)) p n (clock t)

def pending (v : Reading) (m : Move) (src : Source) (t : Moment)
    (xs : List Need) (rs : List Row) : Option (List Need) :=
  if m.date.through t && Many.distinct (xs.map (·.material)) then
    (provider v m src).map fun p => xs.filter fun n =>
      !rs.any (fun x => x.delivers m p n t)
  else none

theorem nobody (rs : List Row) (f : Row → Bool) :
    rs.any f = false ↔ ∀ x ∈ rs, f x = false := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [List.any,ih]

theorem task_iff (v : Reading) (m : Move) (src : Source) (t : Moment)
    (xs : List Need) (rs : List Row) (n : Need) :
    (∃ ys, pending v m src t xs rs = some ys ∧ n ∈ ys) ↔
    m.date.through t = true ∧ Many.Distinct (xs.map (·.material)) ∧
     ∃ p, provider v m src = some p ∧ n ∈ xs ∧
      ∀ x ∈ rs, x.delivers m p n t = false := by
  unfold pending
  split
  · next h =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    cases provider v m src <;> simp [a,←Many.distinct_iff,b,List.mem_filter,nobody]
  · next h =>
    simp only [Bool.and_eq_true,Many.distinct_iff] at h
    simp [←and_assoc]; intro a b;exact False.elim (h ⟨a,b⟩)

theorem adequate (r : Row) (m : Move) (p : Person) (n : Need) (t : Moment) :
    r.delivers m p n t = true ↔
      r.transfer=m ∧ r.right=m.key ∧ r.deal=m.id ∧ r.material=n.material ∧ r.fromParty=p ∧
      r.toParty=m.next ∧ r.coversContents=true ∧
      (∃ d, r.received=some d ∧ (clock t).before d=false) ∧
      (match r.material with
       | .information _ => True
       | .document _ => ∃ a, r.form=some a ∧
          (n.acceptedForms=[] ∨ n.acceptedForms.contains a=true)) := by
  cases l : n.acceptedForms <;> cases e : r.received <;> cases k : r.material <;> cases f : r.form <;>
    simp [Row.delivers,Handover.fulfils,proposal,e,k,f,Option.any,and_assoc,l,List.isEmpty]

open Cession.Trials Mail.Trials Mail.Archive
def info : Need := ⟨.information 32,[]⟩
def doc : Need := ⟨.document 31,[.original]⟩
def dataRow : Row := {transfer:=m,right:=7,deal:=11,material:=info.material,fromParty:=3,toParty:=6,coversContents:=true,received:=some ⟨9,0⟩}
def sheet (n : Nat) : Row :=
  {dataRow with deal:=if n=1 then 12 else 11,material:=doc.material,toParty:=if n=2 then 7 else 6,form:=if n=3 then some .copy else some .original,coversContents:=n != 4,received:=if n=5 then none else some ⟨10,0⟩}
def incoming (defect again : Nat) :=
  [dataRow,sheet defect] ++ if again=1 then [{sheet 0 with received:=some ⟨12,0⟩}] else []
def left (v : Reading) (src : Source) (day defect again : Nat) :=
  (pending v m src ⟨day,0⟩ [doc,info] (incoming defect again)).map List.length

theorem statutory :
    left .textual (.statutory none) 8 0 0 = none ∧
    left .byPurpose (.statutory none) 8 0 0 = some 2 ∧
    left .textual .surety 8 0 0 = some 2 ∧
    left .textual (.statutory (some 4)) 11 0 0 = some 2 ∧
    left .textual .transaction 11 0 0 = some 0 ∧
    left .textual .transaction 11 2 0 = some 1 ∧
    left .textual .transaction 12 2 1 = some 0 := by
  repeat' first | apply And.intro | rfl

def transfers (early late : Nat) :=
  series 10000 [letter m 3 8 0, letter u 6 8 0] [u]
    [toRow 51 3 early 4 1,toRow 52 7 late 11 0]
def question (day defect again early late : Nat) : Option (List Nat) := do
  let c ← transfers early late
  let t := clock ⟨day,0⟩
  let inv : Inventory Key Person := ⟨7,11,[doc,info,doc],((incoming defect again).filter (fun x => x.transfer==m)).map Row.toHandover,none⟩
  match c.atTime t,c.stageFor 11 t,inv.outstanding c t,c.adviceAt t with
  | .ok s,.ok (some a),.ok needs,.ok advice =>
      let ids := needs.map fun x => match x.content with
        | .perform act => if act.quantity=a.quantity ∧ x.debtor=3 ∧ x.creditor=6 ∧
            act.deal=11 ∧ act.right=7 then
              if act.material=doc.material then 1 else if act.material=info.material then 2 else 99
            else 99
        | _ => 99
      if left .textual .transaction day defect again = some ids.length then
        some [a.quantity,s.account.holderBalance,(advice.notifiedPayee==7).toNat,ids.length,ids.foldl (·+·) 0]
      else none
  | _,_,_,_ => none

theorem distinction :
    question 8 0 0 2000 8000 = some [8000,8000,1,2,3] ∧
    question 11 1 0 2000 8000 = some [8000,0,1,1,1] ∧
    question 12 1 1 2000 8000 = some [8000,0,1,0,0] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Materials
