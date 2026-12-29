import Dogma.ReplacementLimit



set_option autoImplicit false
namespace Dogma.Optional.Contractor
open Alternative

def repair : Act := ⟨.doAct,.work 2,1⟩
def again : Act := ⟨.doAct,.work 7,1⟩
def faulty := {bake with basis:=.derived 723,acts:=[repair,again]}
def choice : Pair := ⟨repair,again,10⟩
def contract : Text := ⟨faulty,.hierarchy choice,false⟩
def demandable (retry : Nat) := menu ⟨7,0⟩ contract (if retry == 1 then again else repair)

def loss (n : Nat) : Bond := ⟨82,faulty.deal,faulty.debt,.derived 723,10,20,.doAct,.money 1,n⟩




def account (t : Moment) (b : Tender) (n : Nat) (xs : List (Item Delivery)) :=
  if timely faulty choice t b && Trace.ordered xs &&
    xs.all (fun e => e.uid != b.start.uid && e.uid != b.offer.uid &&
      !(b.acceptance.any (fun a => e.uid == a.uid)) && b.start.time.through e.time)
  then some (balance (loss n) t xs) else none

def Separate (b : Tender) (e : Item Delivery) :=
  e.uid ≠ b.start.uid ∧ e.uid ≠ b.offer.uid ∧
  (∀ a, b.acceptance = some a → e.uid ≠ a.uid) ∧ b.start.time.through e.time = true

theorem account_iff (t : Moment) (b : Tender) (n : Nat) (xs : List (Item Delivery)) (z : Account) :
    account t b n xs = some z ↔
      Corresponds faulty choice t b ∧ b.start.time.through faulty.deadline = true ∧
      Trace.Admissible xs ∧ (∀ e ∈ xs, Separate b e) ∧
      ∃ q, Received (loss n) t xs q ∧ Balances n q z := by
  have g (e : Item Delivery) : (!(b.acceptance.any (fun a => e.uid == a.uid))) = true ↔
      ∀ a, b.acceptance = some a → e.uid ≠ a.uid := by
    cases b.acceptance <;> simp [Option.any]
  have h : balance (loss n) t xs = z ↔ ∃ q, Received (loss n) t xs q ∧ Balances n q z :=
    balance_iff _ _ _ _
  simp [account,Separate,must_accept,g,List.all_eq_true,Trace.ordered_iff,h,and_assoc]

def offer (person good accepted : Nat) :=
  let b := Time.tenderAt 8 3 (accepted == 1)
  {b with
    sound:=good == 1,
    start:={b.start with what:={b.start.what with actor:=if person == 1 then 10 else 30}},
    offer:={b.offer with what:={b.offer.what with giver:=if person == 1 then 10 else 30}}}

def pay (n : Nat) : Item Delivery := ⟨5,17,⟨12,4⟩,⟨82,10,20,.money 1,n⟩⟩
def actual := offer 1 1 1
def checkAt : Moment := ⟨12,8⟩
def unpaid (xs : List (Item Delivery)) :=
  (account checkAt actual 30 xs).map Account.openAmount

theorem remedies :
    demandable 0 = some true ∧ demandable 1 = some false ∧
    timely faulty choice checkAt (offer 1 1 0) = true ∧
    completedOn faulty choice checkAt (offer 1 1 0) = false ∧
    completedOn faulty choice checkAt actual = true ∧
    completedOn faulty choice checkAt (offer 0 1 1) = false ∧
    timely faulty choice checkAt (offer 1 0 1) = false ∧
    timely faulty choice checkAt {actual with offer:={actual.offer with what:=⟨17,10,20,.work 8,1⟩}} = false ∧
    timely faulty choice checkAt {actual with offer:={actual.offer with what:=⟨17,10,20,.work 7,2⟩}} = false ∧
    completedOn faulty choice checkAt {actual with acceptance:=some ⟨4,17,⟨12,3⟩,⟨17,20,10,again,some 9⟩⟩} = false ∧
    completedOn faulty choice ⟨12,2⟩ actual = false ∧
    unpaid [] = some 30 ∧ unpaid [pay 8] = some 22 ∧
    unpaid [pay 8,{pay 22 with uid:=6,time:=⟨12,5⟩}] = some 0 ∧
    unpaid [pay 8,pay 8] = none ∧ unpaid [{pay 8 with uid:=4}] = none ∧
    unpaid [{pay 8 with what:=⟨81,10,20,.money 1,8⟩}] = some 30 ∧
    unpaid [{pay 8 with what:=⟨82,10,21,.money 1,8⟩}] = some 30 := by
  repeat' first | apply And.intro | rfl

def history (b : Tender) : Time.History :=
  {Time.blank with reserve:=some b.start,tender:=some b}

def oldField (retry _contractor _quality _actual : Nat) := demandable retry

def eight : Case := {faulty with acts:=[repair,⟨.doAct,.work 7,8⟩]}
def extended : Pair := ⟨repair,⟨.doAct,.work 7,8⟩,10⟩
def offered (n : Nat) :=
  {actual with
    start:={actual.start with what:={actual.start.what with act:=extended.backup}}
    offer:={actual.offer with what:={actual.offer.what with units:=n}}
    acceptance:=none}

theorem range :
    timely eight extended checkAt (offered 7) = false ∧
    timely eight extended checkAt (offered 8) = true ∧
    completedOn eight extended checkAt (offered 8) = false ∧
    oldField 0 1 1 1 = some true ∧
    Time.reply .deadline faulty choice checkAt (history actual) = .replacementDone ∧
    Time.reply .deadline faulty choice checkAt Time.blank = .demand ∧
    oldField 0 1 1 1 = oldField 0 0 0 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Optional.Contractor
