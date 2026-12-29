import Dogma.ReceiptWindowAnswer
import Dogma.OriginalOrderedTests
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
open Receipt Later Redress Redress.Cooperate

theorem initial (a x o) :
    current .withTender a x o = OriginalTrack.current a x o := by
  simp [current,OriginalTrack.current,refusal,show (Window.withTender == Window.untilDenial) = false by rfl]

theorem keeps {v w c i z} (h : OriginalTrack.examine v w c i = some z) :
    examine .withTender v w c i = some z := by
  unfold OriginalTrack.examine at h
  rw [Option.map_eq_some'] at h
  obtain ⟨x,b,rfl⟩ := h
  obtain ⟨a,g⟩ := (OriginalTrack.inspect_iff ..).mp b
  have u := Ordered.previous ((OriginalTrack.check_iff ..).mpr a)
  have t : inspect i = some x :=
    (inspect_iff ..).mpr ⟨(Ordered.check_iff ..).mp u,g⟩
  simp [examine,t,decideOn,OriginalTrack.decideOn,late,OriginalTrack.late,
    active,OriginalTrack.active,allowed,OriginalTrack.allowed,initial]


theorem accepted {v w c i a b}
    (old : examine .withTender v w c i = some a)
    (wide : examine .untilDenial v w c i = some b) :
    a.account = b.account ∧ a.previous = b.previous ∧
    total i.ledger.entries + a.account.left = a.account.original.units := by
  unfold examine at old wide
  cases k : inspect i <;> rw [k] at old wide
  · contradiction
  cases old; cases wide
  exact ⟨rfl,rfl,(Ordered.money ((inspect_iff ..).mp k).1 v).2⟩

theorem wider (v w c i n)
    (h : ((examine .withTender v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true) :
    ((examine .untilDenial v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true := by
  obtain ⟨x,o,k,q,s,r,d,j⟩ := (units_iff ..).mp h
  refine (units_iff ..).mpr ⟨x,o,k,q,s,r,?_,j⟩
  rcases d with ⟨p,u,b,m|⟨l,_⟩⟩|g
  · exact .inl ⟨p,u,b,.inl m⟩
  · contradiction
  · exact .inr g

namespace Tests
open Ordered.Trials

def refusal (id t : Nat) (a : Receipt.Action) : Protest :=
  ⟨⟨fromK id t,a⟩,some 6,none⟩
def attempt (id n t : Nat) (a : Receipt.Action) (available := true) : Offer :=
  ⟨payAt id n t,1,[⟨.term,1⟩],true,true,
    {separable:=true,together:=false,inconvenience:=true,provisions:=[]},none,⟨some (askAt id t),some six,available⟩,
    some (refusal id (t+1) a),none⟩
def hand63 := attempt 3 63 4 .handBack
def issue63 := attempt 3 63 4 .issue
def mark63 := attempt 3 63 4 .explain false
def unmentioned := {a37 with papers:={a37.papers with original:=none}}
def trial (o : Offer) (t := 6) (e := a37) : Input := ⟨bookAt t [e],none,some o⟩

def ask (n : Nat) : Offer :=
  {issue63 with protest:=some (refusal 3 6 .issue),papers:={issue63.papers with request:=some (askAt 3 n)}}

def read (u : Window) (i : Input) :=
  (examine u .atReceipt .own .general i).map fun r =>
    (r.account.left,r.fresh,r.protectedPart)
def yes := some (63,true,some (⟨37,100⟩ : Delay.Part))
def no := some (63,false,(none : Option Delay.Part))

theorem gap :
    read .withTender (trial (ask 4)) = yes ∧
    read .withTender (trial (ask 5)) = no ∧
    read .untilDenial (trial (ask 5) 5) = no ∧
    read .untilDenial (trial (ask 5) 6) = yes ∧
    read .untilDenial (trial (ask 6) 6) = yes ∧
    read .untilDenial (trial (ask 7) 7) = no := by
  repeat' first | apply And.intro | rfl

theorem safeguards :
    read .untilDenial (trial {ask 5 with reply:=some (receiptAt 3 63 7)} 7) = no ∧
    read .untilDenial (trial {ask 5 with reply:=some (receiptAt 3 62 7)} 7) = yes ∧
    read .untilDenial (trial {ask 5 with protest:=some (refusal 2 6 .issue)}) = no ∧
    read .untilDenial (trial {ask 5 with papers:={issue63.papers with
      request:=some {askAt 3 5 with sender:=19}}}) = no ∧
    read .untilDenial (trial {ask 5 with ended:=some (tm 6)}) = no ∧
    read .untilDenial ⟨pair a37 a63,none,some (ask 5)⟩ =
      some (0,false,none) := by
  repeat' first | apply And.intro | rfl

theorem precisely (n : Nat) :
    ((examine .untilDenial .atReceipt .own .general (trial (ask 5))).bind Result.protectedPart).any
      (fun z => z.covers n) = true ↔ 37 ≤ n ∧ n < 100 := by
  change (Delay.Part.mk 37 100).covers n = true ↔ _
  simp [Delay.Part.covers]

end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
