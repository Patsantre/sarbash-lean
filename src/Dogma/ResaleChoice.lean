import Dogma.LossResale
import Dogma.ChattelRollTests
import Dogma.DamagesAsk



set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Dogma.Injury.Resale.Choice
open Redress Chattel
open Redress.Fault.Trials (day)
open Chattel.Trials (a f req breach)

def debtToBuyer (b : Bond) (n : Nat) : Bond :=
  ⟨17,b.deal,b.key,.derived b.key,b.debtor,b.creditor,.doAct,.money 1,n⟩
def timely (x : Bond) (e : Item Delivery) :=
  x.direct e && (day 9).through e.time && e.time.through (day 11)




def relay (b : Bond) : Item Delivery :=
  ⟨42,b.deal,⟨10,3⟩,⟨b.key,b.debtor,b.creditor,b.object,1⟩⟩

def facts (b : Bond) (n : Nat) (conn : Bool) (xs ys : List (Item Delivery)) :=
  {Roll.Tests.contract .independent with
    f:={f with cut:=day 11}, claims:=[a],
    loss:=laterLoss b n conn xs, tape:=delivered :: ys}

def checked (b : Bond) (n : Nat) (xs ys : List (Item Delivery)) :=
  covered b && b.direct (relay b) && delivered.time.earlier (relay b).time &&
  Trace.ordered xs && Trace.ordered (delivered :: ys) &&
  EventKeys.disjoint (delivered :: ys) xs && EventKeys.disjoint [relay b] (delivered :: (xs++ys)) &&
  xs.all (timely (debtToBuyer b n)) && ys.all (timely (newDuty breach (laterLoss b n true xs)))

def afterDelivery (b : Bond) (n : Nat) (conn : Bool) (xs ys : List (Item Delivery)) :=
  if checked b n xs ys then Roll.resolve (facts b n conn xs ys) .delivery else none

theorem accounts (b n conn xs ys w z)
    (h : afterDelivery b n conn xs ys=some (w,some z)) :
    w=none ∧ b.debtor=a.debt.creditor ∧
    (standing b n xs).credited+(standing b n xs).openAmount=n ∧
    Balances n (Roll.paid (facts b n conn xs ys)) z ∧
    ∀ x ∈ xs, ∀ y ∈ ys, x.uid≠y.uid := by
  unfold afterDelivery at h
  split at h
  · rename_i u
    simp only [checked,Bool.and_eq_true] at u
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,_⟩,_⟩,_⟩,_⟩,d⟩,_⟩,_⟩,_⟩ := u
    have t := (Roll.account _ _ _ _ h).2.2
    change Balances (laterLoss b n conn xs).units _ z at t
    rw [exposure] at t
    have x := ((Roll.answers ..).mp h).2.1
    have r : Roll.given (facts b n conn xs ys) ≠ 0 := by
      change (1+volume a.debt (day 11) (ys.filter fun e => e.time.through (day 11)))≠0
      omega
    rw [Roll.award,if_neg (fun v => r v.2)] at x
    exact ⟨x.symm,((covered_iff ..).mp p).2.2.2.2.2.2.2.2.2.1,
      (realized b n conn xs).2.2,t,
      fun i hi j hj => ((EventKeys.disjoint_iff ..).mp d j (by simp [hj]) i hi).symm⟩
  · contradiction

def caseAtCourt (b : Bond) (conn : Bool) (xs ys : List (Item Delivery)) := do
  let _ ← Chattel.order .direct .impossible f [a] a .debtor (req a)
  let q ← fee b (relay b).time 5
  afterDelivery b (q/10000) conn xs ys

def send (n : Nat) := {posting 6 9 n with time:=⟨10,4⟩}
def repay (n : Nat) := {Roll.Tests.cash n with time:=⟨10,5⟩}

theorem chain :
    caseAtCourt next true [] []=some (none,some ⟨0,5,0⟩) ∧
    caseAtCourt next true [send 2] []=some (none,some ⟨0,5,0⟩) ∧
    caseAtCourt next true [send 5] []=some (none,some ⟨0,5,0⟩) ∧
    caseAtCourt next true [send 2] [repay 2]=some (none,some ⟨2,3,0⟩) ∧
    caseAtCourt next true [send 5] [repay 7]=some (none,some ⟨5,0,2⟩) ∧
    caseAtCourt next true [send 2] [{repay 2 with uid:=57}]=none ∧
    caseAtCourt next true [send 2] [{repay 2 with uid:=42}]=none ∧
    caseAtCourt next true [posting 6 8 2] []=none ∧
    caseAtCourt next true [send 2] [send 2]=none ∧
    caseAtCourt next true [{send 2 with deal:=4}] []=none ∧
    caseAtCourt next true [] [{repay 2 with what:=⟨43,2,9,.money 1,2⟩}]=none ∧
    caseAtCourt next false [] []=none := by
  repeat' first | apply And.intro | rfl

open Forfeit.Court.Total (split)
theorem jointly (p d : Nat) :
    let g := split .common .offset p d 0 0
    g.more=d-p ∧ g.total=max p d ∧
    Selection.sought .accrued .damages .offset d 0 0 (g.award,g.more)=d-p ∧
    Selection.sought .received .damages .offset d 0 0 (g.award,g.more)=d := by
  simp [split,Forfeit.Court.Total.Sum.total,Selection.sought]
  omega
theorem readings :
    more .explanation {ban with used:=false} 7=some 7 ∧
    more .quotation {ban with used:=false} 7=some 7 ∧
    (split .common .offset 15 40 0 0).more=25 ∧
    Selection.sought .accrued .damages .offset 40 0 0 (15,25)=25 ∧
    Selection.sought .received .damages .offset 40 0 0 (15,25)=40 := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Resale.Choice
