import Dogma.ForfeitReply
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Forfeit.Law.Pressure
open Obligations.Penalty (Tariff)
open Writing (Offer Valid)



def consequence (s : Situation) (m : Item Message) (threshold : Nat) :=
  asProposed s m && decide (m.what.rate < threshold ∧ threshold ≤ s.original)

theorem threshold_iff (s m threshold) :
    consequence s m threshold=true ↔
    asProposed s m=true ∧ 0<threshold ∧ m.what.rate<threshold ∧ threshold≤s.original := by
  simp only [consequence,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,j,k⟩;exact ⟨h,by omega,j,k⟩
  · rintro ⟨h,_,j,k⟩;exact ⟨h,j,k⟩

theorem motiveAndPay (s m threshold) (r f p)
    (h : consequence s m threshold=true) :
    amount .author s m r f p=[floor (fixed s.original)] ∧
    m.what.rate < threshold ∧ threshold ≤ s.original ∧
    (status s m r f p=.effective → amount .citation s m r f p=[.reductionOpen]) := by
  obtain ⟨u,_,g,k⟩ := (threshold_iff ..).mp h
  exact ⟨unchanged _ _ _ _ _ u,g,k,unresolved s m r f p⟩




structure Talks where
  opportunitiesD : Nat
  opportunitiesK : Nat
  willingToAdd : Bool
  events : List (Item Message)
  deriving Repr, DecidableEq

def hypothesis (xs : List Talks) :=
  xs≠[] ∧ ∀ x ∈ xs, x.opportunitiesK<x.opportunitiesD ∧ x.willingToAdd=false

def attempts (v : Reading) (s : Situation) (xs : List Talks) :=
  (xs.filter (fun r => chain v s r.events)).length

def one (xs : List (Item Message)) : Talks := ⟨3,1,false,xs⟩

theorem differentRisk (v : Reading) (s : Situation) (n : Nat) (t : Moment)
    (a : s.b.debtor≠s.b.creditor) (z : n<s.original) (early : t.earlier s.cut=true) :
    ∃ xs ys, hypothesis xs ∧ hypothesis ys ∧
      xs.map (fun x => (x.opportunitiesD,x.opportunitiesK,x.willingToAdd))=
      ys.map (fun x => (x.opportunitiesD,x.opportunitiesK,x.willingToAdd)) ∧
      attempts v s xs=0 ∧ attempts v s ys=ys.length ∧ 0<ys.length := by
  have ok (e) : hypothesis [one e,one e] := by simp [hypothesis,one]
  let x := exchange v s n t
  have h : chain v s x=true := (witness v v s n t a z early).mpr rfl
  have k : chain v s []=false := rfl
  exact ⟨_,_,ok [],ok x,rfl,by simp [attempts,one,k],by simp [attempts,one,h],by simp⟩

namespace Example
open Writing.Trials (sale)
def sample : Situation := ⟨sale,16,2,100,⟨10,0⟩⟩
def reduceBy (n : Nat) : Item Message :=
  ⟨2,sale.deal,⟨5,1⟩,say sample .propose 2 3 n⟩
def draft := reduceBy 40
def urge : Item Message :=
  ⟨1,sale.deal,⟨5,0⟩,say sample .induce 3 2 40⟩
def reply : Item Response := ⟨3,sale.deal,⟨5,2⟩,⟨2,draft.what,3,2,true⟩⟩

theorem directionAndRisk :
    chain .printed sample [urge,draft]=true ∧
    chain .inferred sample [urge,draft]=false ∧
    chain .inferred sample [{urge with what:=say sample .induce 2 3 40},draft]=true ∧
    chain .printed sample [urge]=false ∧
    chain .printed sample [urge,{draft with what:={draft.what with episode:=17}}]=false ∧
    chain .printed sample [urge,{draft with what:=say sample .propose 3 2 40}]=false ∧
    consequence sample draft 50=true ∧ consequence sample draft 40=false ∧
    consequence sample draft 101=false ∧ consequence sample (reduceBy 0) 1=true ∧
    consequence sample (reduceBy 100) 100=false := by
  repeat' first | apply And.intro | rfl

theorem formAndEffect :
    status sample draft none .signed .yes=.notAgreed ∧
    status sample draft (some reply) .signed .yes=.effective ∧
    status sample draft (some {reply with what:={reply.what with text:=(reduceBy 41).what}})
      .signed .yes=.notAgreed ∧
    status sample draft (some {reply with time:=⟨5,0⟩}) .signed .yes=.notAgreed ∧
    status sample draft (some {reply with time:=⟨10,1⟩}) .signed .yes=.notAgreed ∧
    status sample draft (some reply) .signed .unknown=.unresolved ∧
    amount .citation sample draft none .signed .yes=[floor (fixed 100)] ∧
    amount .citation sample draft (some reply) .signed .yes=[.reductionOpen] ∧
    amount .author sample draft (some reply) .signed .yes=[floor (fixed 100)] ∧
    amount .author sample draft none .signed .yes=[floor (fixed 100)] := by
  repeat' first | apply And.intro | rfl
end Example
end Dogma.Forfeit.Law.Pressure
