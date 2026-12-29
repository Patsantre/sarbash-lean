import Dogma.AmendChain
set_option autoImplicit false
namespace Dogma.Personal.Amend.Chain

def silent (f : File) (x : Edit) :=
  assents x.proposal f.cut f.known (letters f x)=false

theorem noIncrease (v f s x) (blank : f.advance={}) (h : silent f x) :
    (step v f s x).2.amount≤s.2.amount := by
  unfold silent at h
  simp only [step,terms,blank,h,Bool.false_or]
  split
  · exact Nat.le_refl _
  split
  · rename_i g
    rcases ((scope_iff ..).mp g).2 with y|y
    · exact y.2.1
    simpa using y.1
  simp [limited,Nat.min_le_left]

theorem earlier (v f n s xs t) (trail : History v f n s xs t)
    (a : f.advance={}) (h : ∀ x∈xs,silent f x) : t.2.amount≤s.2.amount := by
  induction trail with
  | start => exact Nat.le_refl _
  | @add n x xs t s z ok k _ ih =>
    have u := noIncrease v f s x a (h x (List.mem_cons_self ..))
    rw [(changed _ _ _ _ _ _ ok).mpr k] at u
    exact Nat.le_trans (ih fun e p => h e (List.mem_cons_of_mem _ p)) u

theorem unboundedIsSame (v : Scope) (f : File) (xs : List Edit) :
    run v {f with advance:=unbounded} xs=run v {f with advance:={}} xs := by
  have same (n s ys) :
      walk v {f with advance:=unbounded} n s ys=walk v {f with advance:={}} n s ys := by
    induction ys generalizing n s with
    | nil => rfl
    | cons x ys ih =>
      rw [walk,walk]
      have r : regular {f with advance:=unbounded} n x=regular {f with advance:={}} n x := rfl
      have b : step v {f with advance:=unbounded} s x=step v {f with advance:={}} s x :=
        blank v s.2 x.proposal (letters f x) f.cut f.known
      rw [r,b,ih]
  unfold run
  rw [same]
  rfl

def growth (s : State) (x : Edit) :=
  decide (s.2.amount<x.proposal.terms.amount) || x.proposal.timeRisk || x.proposal.otherHarm



def contrast (s : State) (x : Edit) :=
  let y := terms .whole s.2 x.proposal {} [] x.proposal.day x.proposal.day
  (y,if growth s x then none else some y.2)

theorem keep (s x) (g : growth s x=true) :
    contrast s x=((x.proposal.terms,⟨min s.2.amount x.proposal.terms.amount,s.2.date⟩),none) := by
  have n : stays s.2 x.proposal {}=false := by
    cases t : x.proposal.timeRisk <;> cases a : x.proposal.otherHarm <;>
      simp [growth,t,a,stays,harmless,allowedDate] at g ⊢ <;> omega
  simp [contrast,terms,g,n,limited,assents]

def bounds (start : Nat) (amount span : Option Nat) : Advance :=
  ⟨true,amount,span.map (start+·)⟩

theorem duration (start : Nat) (a c m w) (fromDate : start≤a.date) :
    allowedDate a c (bounds start m (some w))=true ↔
      a.date≤c.terms.date ∧ c.terms.date-start≤w := by
  simp [date_iff,DateRange,bounds];omega
end Dogma.Personal.Amend.Chain
