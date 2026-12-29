import Dogma.ReadingThree
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Repeat.Pathway.Cash
open Life Life.Ledger Mixed Revision Integrated Common

open Revision.Integrated.Tests (net)
def standing (b : Opening) (rs : List Step) :=
  (net (whoK b) (tape b rs), net (whoP b) (tape b rs), net (whoD b) (tape b rs))

variable {i : Integrated.Request} {s : Supplement} {t : Moment} {q : Plan}
  {rs : List Step} {d : Dossier} {w : Facts} {p : Rights} {z : Book} {u n : Nat}

theorem settlement (ok : examine i s t q rs=some d)
    (run : ⟨w,p,.ok z⟩ ∈ d.versions) (pair : PersonalPair d.basis u n) :
    standing d.basis rs=((u : Int)+n-amount direct rs-amount back rs,
      (amount direct rs : Int)+amount regress rs-n,(amount back rs : Int)-amount regress rs-u) := by
  obtain ⟨h,j,k⟩ := three _ _ _ _ _ _ _ _ _ (((success_iff ok _ _ _).mp run).2.2) pair
  exact Prod.ext h (Prod.ext j k)

theorem balanced_iff (ok : examine i s t q rs=some d)
    (run : ⟨w,p,.ok z⟩ ∈ d.versions) (pair : PersonalPair d.basis u n) :
    standing d.basis rs=((u : Int),0,-(u : Int)) ↔
      amount direct rs+amount regress rs=n ∧ amount back rs=amount regress rs := by
  rw [settlement ok run pair]
  simp only [Prod.mk.injEq];omega

theorem reimbursement (ok : examine i s t q rs=some d)
    (run : ⟨w,p,.ok z⟩ ∈ d.versions) (pair : PersonalPair d.basis u n)
    (full : amount regress rs=n) :
    amount direct rs=0 ∧ amount back rs≤n ∧
    standing d.basis rs=((u : Int)+n-amount back rs,0,(amount back rs : Int)-n-u) ∧
    (standing d.basis rs=((u : Int),0,-(u : Int)) ↔ amount back rs=n) := by
  obtain ⟨a,b,_⟩ := bothLimits ok _ _ _ run
  rw [←pair.2.2.2] at a b
  rw [balanced_iff ok run pair,settlement ok run pair]
  simp only [Prod.mk.injEq]; omega

theorem refund (ok : examine i s t q rs=some d)
    (run : ⟨w,p,.ok z⟩ ∈ d.versions) (pair : PersonalPair d.basis u n)
    (full : amount direct rs=n) :
    amount regress rs=0 ∧ amount back rs=0 ∧
    standing d.basis rs=((u : Int),0,-(u : Int)) := by
  obtain ⟨a,b,_⟩ := bothLimits ok _ _ _ run
  rw [←pair.2.2.2] at a b
  rw [balanced_iff ok run pair]
  omega
end Dogma.Repeat.Pathway.Cash
