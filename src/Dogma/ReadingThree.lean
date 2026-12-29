import IntegratedCases
import Dogma.ReadingReceiptTitle
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common

open Revision.Integrated.Tests (net)



def cash (b : Opening) : List Step → List Event
  | [] => []
  | r::rs => match r.kind with
    | .pay a => (receipt b.history r a).event :: cash b rs
    | .restore =>
      ⟨r.id,r.debt,r.atTime.day,r.atTime.pos,.paid r.byWhom r.toWhom b.history.e.claim.debtor r.sum⟩ :: cash b rs
    | _ => cash b rs

def whoK (b : Opening) := b.history.file.creditor
def whoD (b : Opening) := b.history.e.claim.debtor
def whoP (b : Opening) := b.history.e.claim.holder

def Separate (b : Opening) :=
  whoK b≠whoP b ∧ whoK b≠whoD b ∧ whoP b≠whoD b

theorem aggregate (b t q p x rs z) (ok : Fits b t q p x rs z) (diff : Separate b) :
    net (whoK b) (cash b rs)= -(amount direct rs : Int)-amount back rs ∧
    net (whoP b) (cash b rs)= (amount direct rs : Int)+amount regress rs ∧
    net (whoD b) (cash b rs)= (amount back rs : Int)-amount regress rs := by
  obtain ⟨h,j,g⟩ := diff
  induction ok with
  | empty => simp [net,cash,amount]
  | @more x y _ r rs can _ ih =>
    obtain ⟨k,u,d⟩ := ih
    have names := can.1.2.2.2.2.2.1
    unfold whoK whoP whoD at *
    cases a : r.kind with
    | choose e => simp [cash,amount,direct,regress,back,a,k,u,d]
    | submit => simp [cash,amount,direct,regress,back,a,k,u,d]
    | pay e =>
      cases e <;> simp [persons,liable,a] at names <;>
        simp [cash,amount,direct,regress,back,a,receipt,net,k,u,d,names.1,names.2,
          h,h.symm,j,j.symm,g,g.symm] <;> omega
    | restore =>
      simp [persons,a] at names
      simp [cash,amount,direct,regress,back,a,net,k,u,d,names.1,names.2,
        h,h.symm,j,j.symm,g,g.symm]
      all_goals omega

def tape (b : Opening) (rs : List Step) :=
  b.history.e.obligation.paid :: b.history.e.second :: cash b rs

def PersonalPair (b : Opening) (u n : Nat) :=
  Separate b ∧
  b.history.e.obligation.paid.fact=.paid (whoD b) (whoK b) (whoD b) u ∧
  b.history.e.second.fact=.paid (whoP b) (whoK b) (whoD b) n ∧
  n=b.history.e.claim.limit

theorem three (b t q p x rs z u n) (ok : Fits b t q p x rs z) (pair : PersonalPair b u n) :
    net (whoK b) (tape b rs)=(u : Int)+n-amount direct rs-amount back rs ∧
    net (whoP b) (tape b rs)=(amount direct rs : Int)+amount regress rs-n ∧
    net (whoD b) (tape b rs)=(amount back rs : Int)-amount regress rs-u := by
  obtain ⟨k,a,d⟩ := aggregate _ _ _ _ _ _ _ ok pair.1
  obtain ⟨⟨e,f,g⟩,h,j,_⟩ := pair
  simp [tape,net,h,j,k,a,d,e,e.symm,f,f.symm,g,g.symm]
  all_goals omega
end Dogma.Repeat.Pathway.Cash
