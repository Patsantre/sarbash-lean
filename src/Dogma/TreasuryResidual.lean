import Dogma.TreasuryTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Edict.Treasury.Residual
open Redress.Delay (openAt)
open Revival (accepted Refusal)

def notices (a : Claim) (t : Moment) :=
  a.caseFile.refusals.filter (accepted a.interval a.caseFile.events t t)

def left (a : Claim) (t : Moment) (e : Refusal) :=
  let c := calendar a.caseFile.debt a.caseFile.due (positions a t)
  (orderOf a).scope.members.filter (fun i => openAt c i e.received)

def sameTime (a : Claim) (t : Moment) (e : Refusal) :=
  (positions a t).any (fun s => s.time == e.received &&
    s.what.part.members.any (orderOf a).scope.covers)



def exposure (a : Claim) (t : Moment) :=
  (orderOf a).scope.members.any (fun i => history {a with index:=i} t)

theorem witness (a t) :
    exposure a t=true ↔ ∃ i, history {a with index:=i} t=true := by
  simp only [exposure,List.any_eq_true]
  constructor
  · rintro ⟨i,_,v⟩
    exact ⟨i,v⟩
  · rintro ⟨i,v⟩
    refine ⟨i,?_,v⟩
    rw [Redress.Delay.part]
    simp only [history,Bool.and_eq_true] at v
    exact of_decide_eq_true v.1.2



def subject (a : Claim) (t : Moment) : Option (List Nat) := do
  let [e] := notices a t | none
  guard (exposure a t && decided a t t == .refused && !sameTime a t e)
  return left a t e

theorem independent (a : Claim) (t : Moment) (i : Nat) :
    subject {a with index:=i} t = subject a t := by rfl

theorem exactUnits (a : Claim) (t : Moment) (e : Refusal) (one : notices a t = [e])
    (h : exposure a t = true) (status : decided a t t = .refused)
    (w : sameTime a t e = false) (i : Nat) :
    (∃ xs, subject a t = some xs ∧ i ∈ xs) ↔ i ∈ (orderOf a).scope.members ∧
     openAt (calendar a.caseFile.debt a.caseFile.due (positions a t)) i e.received = true := by
  simp [subject,one,h,status,w,left,guard,List.mem_filter]

theorem spent (a t e) (one : notices a t = [e])
    (gone : ∀ i ∈ (orderOf a).scope.members,
      openAt (calendar a.caseFile.debt a.caseFile.due (positions a t)) i e.received = false)
    (xs : List Nat) (ok : subject a t = some xs) : xs = [] := by
  by_cases h : exposure a t = true ∧ decided a t t = .refused ∧ sameTime a t e = false
  · cases xs with
    | nil => rfl
    | cons i rest =>
      obtain ⟨mem,k⟩ := (exactUnits a t e one h.1 h.2.1 h.2.2 i).mp
        ⟨_,ok,List.mem_cons_self _ _⟩
      rw [gone i mem] at k
      contradiction
  · simp [subject,one,guard] at ok
    exact (h ok.1).elim

open Export (day shipment)
open Tests
def file (hi d : Nat) (review := Revival.Review.atCut) :=
  {prior with
    shippedGoods:=[shipment 8 0 2,shipment 12 6 10,shipment 16 2 hi],
    interval:={prior.interval with asOf:=review},
    caseFile:={prior.caseFile with refusals:=[Revival.Tests.refuse (day d)]}}

theorem cargo :
    ask (file 6 17) = .reviewed .refused (some 6) ∧
    subject (file 6 17) (day 20) = some [] ∧
    subject (file 4 17) (day 20) = some [5,4] ∧
    subject (file 4 16) (day 20) = none ∧
    ask (file 6 17 .retrospective) = .incompatibleDelivery .refused ∧
    subject (file 6 17 .retrospective) (day 20) = none := by
  repeat' first | apply And.intro | rfl
def partialHistory (i : Nat) (n := 3) :=
  {file 5 17 with index:=i,shippedGoods:=
    [shipment 8 0 n,shipment 12 6 10] ++ (if n<5 then [shipment 16 n 5] else [])}

theorem positionsMatter :
    history (partialHistory 2) (day 20)=false ∧
    history (partialHistory 3) (day 20)=true ∧
    subject (partialHistory 2) (day 20)=some [5] ∧
    subject (partialHistory 3) (day 20)=some [5] ∧
    subject (partialHistory 99) (day 20)=some [5] ∧
    exposure (partialHistory 3 6) (day 20)=false ∧
    subject (partialHistory 3 6) (day 20)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Treasury.Residual
