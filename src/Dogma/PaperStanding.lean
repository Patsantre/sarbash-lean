import Dogma.PaperChallenge




set_option autoImplicit false
namespace Dogma.Receipt.Challenge.Standing

def effective (w : Weight) := w==.presumedEnded || w==.contested

theorem remains (b d x t v) :
    effective (weight b d x t v)=true ↔ Paper b d x t ∧ x.heldBy=b.debtor ∧ v≠.yes := by
  simp only [effective,weight,← paper_iff]
  cases samePaper b d x t <;> cases v <;> by_cases h : x.heldBy=b.debtor <;>
    simp [h] <;> split <;> simp

theorem conflict (b d x t v) :
    weight b d x t v=.contested ↔ Paper b d x t ∧ x.heldBy=b.debtor ∧ v=.conflict := by
  simp only [weight,← paper_iff]
  cases samePaper b d x t <;> cases v <;> by_cases h : x.heldBy=b.debtor <;>
    simp [h] <;> split <;> simp

def facts (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (p : Proof) :=
  if p.subject==b && p.deed==d && p.position==x && x.found.through p.submitted then
    match p.decision with
    | none => Evidence.unknown
    | some (u,v) => if p.submitted.through u && u.through t then v else .unknown
  else .unknown

def Established (b : Bond) (d : DebtPaper) (x : Location) (t : Moment) (p : Proof) :=
  p.subject=b ∧ p.deed=d ∧ p.position=x ∧ x.found.through p.submitted=true ∧
    ∃ u, p.decision=some (u,Evidence.yes) ∧ p.submitted.through u=true ∧ u.through t=true

theorem met (b d x t p) : facts b d x t p=.yes ↔ Established b d x t p := by
  have test (g : Bool) (w : Evidence) : (if g then w else .unknown)=Evidence.yes ↔ g=true ∧ w=.yes := by
    cases g <;> simp
  unfold facts Established
  rw [test]
  cases p.decision with
  | none => simp
  | some z =>
    cases z
    simp only [test]
    simp [and_assoc,and_left_comm,and_comm]

def assess (b d x t p) := weight b d x t (facts b d x t p)

theorem quote (b d x t p) :
    effective (assess b d x t p)=true ↔
      Paper b d x t ∧ x.heldBy=b.debtor ∧ ¬Established b d x t p := by
  rw [assess,remains,←met]

theorem against (b d x t p) :
    assess b d x t p=.rebutted ↔
      Paper b d x t ∧ x.heldBy=b.debtor ∧ Established b d x t p := by
  rw [assess,rebuttal_iff,met]

theorem author (b d x t p) (s : p.author=b.creditor) : assess b d x t p=read b d x t p := by
  simp [assess,read,facts,evidence,s] <;> rfl

theorem anyone (b d x t p k) : assess b d x t {p with author:=k}=assess b d x t p := rfl

theorem amount (b d x t p xs) :
    (dashboard b xs d x t (facts b d x t p)).1=balance b t xs ∧
    (dashboard b xs d x t (facts b d x t p)).2=assess b d x t p := ⟨rfl,rfl⟩

end Dogma.Receipt.Challenge.Standing
