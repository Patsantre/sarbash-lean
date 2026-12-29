import Dogma.ResidualPlace
import Dogma.ExpensePoint



set_option autoImplicit false
namespace Dogma.Venue.Attend

structure Visit where
  debt : Bond
  who : Person
  whom : Person
  site : Nat
  deriving Repr, DecidableEq

def fromDebtor (c : Case) : Visit :=
  ⟨c.claim,c.claim.debtor,c.claim.creditor,c.creditorHomeAtBirth.address⟩
def toDebtor (c : Case) : Visit :=
  ⟨c.claim,c.claim.creditor,c.claim.debtor,c.debtorHome.address⟩

def rest (c : Case) :=
  match c.category with
  | .residual => true
  | .goods (.short pro xs _) => !pro || (knownSites false c.born xs).isEmpty
  | _ => false

def LastResort (c : Case) :=
  c.category=.residual ∨
    ∃ pro xs pickup,c.category=.goods (.short pro xs pickup) ∧
      (pro=false ∨ ¬∃ a,IsWarehouse false c xs a)

theorem noneApply (c : Case) : rest c=true ↔ LastResort c := by
  have emptySites (xs : List Site) : (knownSites false c.born xs).isEmpty=true ↔
      ¬∃ a,IsWarehouse false c xs a := by
    simp only [empty,knownSites_iff,IsWarehouse]
  cases h : c.category with
  | goods r => cases r <;> simp [LastResort,rest,h,emptySites,and_assoc]
  | _ => simp [LastResort,rest,h]

def complete (c : Case) (allKnown : Bool) :=
  allKnown && c.claim.creditor != c.claim.debtor && c.claim.conduct==.doAct &&
    isKind c && (specific .explanation c).isEmpty

def usual (c : Case) (allKnown : Bool) :=
  if complete c allKnown then
    if c.category=.cash then some (fromDebtor c)
    else if rest c then some (toDebtor c) else none
  else none

theorem defaultRule (c k z) : usual c k=some z ↔
    k=true ∧ c.claim.creditor≠c.claim.debtor ∧ c.claim.conduct=.doAct ∧
    isKind c=true ∧ (¬∃ n,Contains .explanation c n) ∧
    ((c.category=.cash ∧ z=fromDebtor c) ∨ (LastResort c ∧ z=toDebtor c)) := by
  have valid : complete c k=true ↔ k=true ∧ c.claim.creditor≠c.claim.debtor ∧
      c.claim.conduct=.doAct ∧ isKind c=true ∧ ¬∃ n,Contains .explanation c n := by
    simp [complete,empty,specific_iff,and_assoc]
  simp only [←and_assoc] at valid
  rw [←and_assoc,←and_assoc,←and_assoc,←and_assoc,←valid]
  cases h : complete c k
  · simp [usual,h]
  · by_cases e : c.category=.cash
    · have a : ¬LastResort c := by simp [LastResort,e]
      simp [usual,h,e,a]
      exact eq_comm
    · cases a : rest c <;> simp [usual,h,e,←noneApply,a]
      exact eq_comm

theorem location (c k z) (g : usual c k=some z) :
    z.site∈answers .explanation .all false c ∧ z.debt=c.claim := by
  obtain ⟨_,_,_,a,m,h⟩ := (defaultRule ..).mp g
  rcases h with ⟨e,rfl⟩|⟨u,rfl⟩
  · exact ⟨(residence _ _ _ _ _ a m e).mpr rfl,rfl⟩
  refine ⟨(noPointer _ _ _ _ _ a m).mpr ?_,rfl⟩
  rcases u with e|⟨p,xs,r,e,n⟩
  · simp [Statutory,e,toDebtor]
  · simpa [Statutory,e,toDebtor] using
      (show p=true ∧ IsWarehouse false c xs c.debtorHome.address ∨
        p=false ∨ ¬∃ b, IsWarehouse false c xs b from Or.inr n)



def pickup (c : Case) (agreed : Visit) :=
  c.claim.basis==.agreement && c.category==.cash && isKind c &&
    c.claim.debtor != c.claim.creditor && agreed==toDebtor c &&
    c.pointers.written.contract==some agreed.site &&
    decide (agreed.site∈answers .explanation .all false c)
def appears (c : Case) (t : Moment) (z : Visit) (act : Item Visit) :=
  act.deal==c.claim.deal && act.what==z && c.born.through act.time && act.time.through t

theorem attendance (c k z t e) (v : usual c k=some z) :
    appears c t z e=true ↔ e.deal=c.claim.deal ∧ e.what.debt=c.claim ∧
    e.what.who=z.who ∧ e.what.whom=z.whom ∧ e.what.site=z.site ∧
    c.born.through e.time=true ∧ e.time.through t=true := by
  have debt := (location _ _ _ v).2
  cases e with | mk u d m a =>
    cases a
    cases z
    simp only at debt
    simp [appears,debt,and_assoc]

def costs (c : Case) (k : Bool) (n : Nat) (xs : Costs.Point.Record) :=
  if usual c k=some (fromDebtor c) then
    Costs.Point.single ⟨c.claim,.transport,n⟩ xs
  else []

theorem noSpecialCost (c k n) (h : c.category=.cash) (g : complete c k=true) :
    costs c k n []=[⟨c.claim.debtor,n,[]⟩] := by
  simp [costs,usual,g,h]
  rfl
end Dogma.Venue.Attend
