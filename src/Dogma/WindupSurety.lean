import Dogma.WindupFund
set_option autoImplicit false
namespace Dogma.Windup.Security
open Personal.End (Reading Demand count keeps Saved)




structure Coverage where
  book : Book
  debt : Key
  bond : Personal.End.Bond
  currency : Key

def link (z : Coverage) :=
  let b := z.book.obligation
  let a := z.bond
  b.key==z.debt && z.debt==a.debt && a.lender==b.creditor &&
    a.guarantor != b.creditor && a.guarantor != b.debtor && a.warranty != b.key &&
    b.object== .money z.currency && b.conduct== .doAct &&
    a.opens.through a.closes && a.opens.through z.book.entry.when

def absorbed (z : Coverage) :=
  (atClose z.book).credited - (z.book.obligation.units-z.bond.cap)

def eligible (z : Coverage) (x : Nat) :=
  decide (absorbed z≤x ∧ x<z.book.obligation.units)

theorem neverCharged (z : Coverage) (a : (atClose z.book).credited=0) :
    absorbed z=0 := by simp [absorbed,a]

def protectedUnit (v : Reading) (z : Coverage) (ds : List Personal.End.Demand) (c s : Moment) (j : Nat) :=
  link z && (writeOff z.book .debtor c s .yes).isSome &&
  keeps v z.bond z.book.entry.when ds (eligible z) .liquidation j

theorem coverage (v z ds c s j) :
    protectedUnit v z ds c s j=true ↔
    link z=true ∧ (∃ n,writeOff z.book .debtor c s .yes=some n) ∧
    Saved v z.bond z.book.entry.when ds (eligible z) .liquidation j := by
  cases h : writeOff z.book .debtor c s .yes <;> simp [protectedUnit,h,Personal.End.unit_iff,and_assoc]

theorem actual (v z ds c s j) (h : protectedUnit v z ds c s j=true) :
    Closed z.book.entry c s ∧ absorbed z≤j ∧
    j<z.book.obligation.units ∧ j<z.bond.cap ∧
    ∃ d ∈ ds, d.debt=z.book.obligation.key ∧ d.warranty=z.bond.warranty ∧
      d.source=z.book.obligation.creditor ∧ d.target=z.bond.guarantor ∧
      (d.sent.earlier z.book.entry.when=true ∨
       v.concurrentFirst=true ∧ d.sent=z.book.entry.when) ∧ d.lo≤j ∧ j<d.hi := by
  obtain ⟨g,⟨n,k⟩,t,m,w⟩ := (coverage ..).mp h
  have p := ((ceased ..).mp k).2.2.1
  simp only [eligible,decide_eq_true_eq] at m
  simp only [link,Bool.and_eq_true,beq_iff_eq,and_assoc] at g
  rcases w with w|⟨_,d,f,r,a,b,i,_,_,_,_,l,o⟩
  · contradiction
  exact ⟨p,m.1,m.2,t,d,f,r.trans (g.1.trans g.2.1).symm,a,b.trans g.2.2.1,i,l,o⟩

def covered (v : Reading) (z : Coverage) (ds : List Personal.End.Demand) (c s : Moment) :=
  count (protectedUnit v z ds c s) z.book.obligation.units

theorem preserves (v z ds c s) :
    covered v z (ds++ds) c s=covered v z ds c s := by
  have f : protectedUnit v z (ds++ds) c s=protectedUnit v z ds c s := by
    funext i
    unfold protectedUnit
    rw [Personal.End.once]
  rw [covered,covered,f]
end Dogma.Windup.Security
