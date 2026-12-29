import Dogma.FineLoss


set_option autoImplicit false
namespace Dogma.Forfeit.Court.Bench.Record
structure File where
  considered : Claim
  evidence : Proofs
  deriving DecidableEq

def admissible (v k) (f : File) (c : Claim) (n : Nat) :=
  f.considered==c && common v k c f.evidence n

theorem admissible_iff (v k f c n) : admissible v k f c n=true ↔
    f.considered=c ∧ Law.File.Fine.fileRows c.page≠[] ∧
    ∀ r ∈ Law.File.Fine.fileRows c.page, Allowed v k c f.evidence r n := by
  simp only [admissible,Bool.and_eq_true,beq_iff_eq,every]

theorem fixed (v k f c d n m) (h : admissible v k f c n=true) (g : admissible v k f d m=true) :
    c=d ∧ c.original=d.original ∧ c.page.papers.coin=d.page.papers.coin ∧
    c.principal=d.principal ∧ c.missed=d.missed ∧ c.origin=d.origin := by
  have p := ((admissible_iff ..).mp h).1.symm.trans ((admissible_iff ..).mp g).1
  subst d
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def balance (v k) (f : File) (c : Claim) (n : Nat) (d : Redress.Loss) (s cut : Moment)
    (xs : List (Item Delivery)) :=
  if f.considered==c then Compensate.post v k ⟨c,f.evidence,d,s⟩ n cut xs else none

theorem ledger (v k f c n d s cut xs z) : balance v k f c n d s cut xs=some z ↔
    admissible v k f c n=true ∧
    Compensate.post v k ⟨c,f.evidence,d,s⟩ n cut xs=some z := by
  rw [balance,Defects.if_result,admissible,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,h,_⟩ := (Compensate.accounting ..).mp b
    obtain ⟨_,_,m,_⟩ := (Compensate.rules ..).mp h
    exact ⟨⟨a,m⟩,b⟩
  · exact fun h => ⟨h.1.1,h.2⟩
end Dogma.Forfeit.Court.Bench.Record
