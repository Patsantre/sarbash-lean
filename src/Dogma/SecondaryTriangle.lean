import Dogma.SecondaryTried
import Dogma.SecondaryPrefixLimits
import Dogma.WarningVerified


set_option autoImplicit false
namespace Dogma.Secondary.Triangle
open Means.Instant Means.Instant.Presentation
open Offset

structure Claim where
  file : Docket
  demand : Presentation.Demand
  law : View
  branch : Choice
  complete : Dogma.Evidence

def current (x : Claim) := Prefix.residual x.file
def externalAnswer (x : Claim) :=
  Prefix.reviewAt x.law x.file x.demand x.complete
def reaches (r : Result) (d : Presentation.Demand) :=
  (ends r.maySeek).any (answerAt d.what.amount)

theorem canAsk (r d) : reaches r d=true ↔ ∃ n,r.maySeek.allows n=true ∧ d.what.amount≤n := by
  rw [reaches,List.any_eq_true,ends_iff]
  simp [answerAt]

def hearClaim (x : Claim) : Option Result := do
  if externalAnswer x != some (.assessed .yes) then none else
  let r ← Add.here x.law (current x) x.demand.time x.branch
  if reaches r x.demand then some r else none

def Reviewed (x : Claim) (r : Result) :=
  externalAnswer x=some (.assessed .yes) ∧
    (∃ rows, consult x.law (current x) x.demand.time=some rows ∧
      (x.branch,.found r)∈rows) ∧ ∃ n,r.maySeek.allows n=true ∧ x.demand.what.amount≤n

theorem hearing (x r) : hearClaim x=some r ↔ Reviewed x r := by
  simp only [hearClaim,Reviewed,←Tried.record,←canAsk]
  cases a : Add.here x.law (current x) x.demand.time x.branch with
  | none => simp
  | some y =>
    by_cases k : externalAnswer x=some (.assessed .yes)
    · cases b : reaches y x.demand <;> simp [b,k] <;> intro g <;> cases g <;> simp_all
    simp [k]

theorem bound {x r} (h : hearClaim x=some r) :
    0<x.demand.what.amount ∧ x.demand.what.amount≤r.booked.principalLeft ∧
    x.demand.what.amount≤x.file.relation.bound ∧
    (Prefix.opening x.file).credited+r.booked.principalLeft+r.booked.cash+r.booked.net=
      x.file.relation.debt.units ∧
    Permitted x.law (current x) x.demand.time x.branch
      (r.maySeek.block.hi) := by
  obtain ⟨k,⟨_,f,m⟩,n,p,q⟩ := (hearing ..).mp h
  obtain ⟨j,_,u⟩ := Prefix.bookkeeping _ _ _ _ _ k _ _ _ f m
  have good := ((Prefix.current ..).mp k).2.2.2
  have pos := ((examine_iff ..).mp good).1.2.2.2.2.2.2.1
  have limit := u n p
  refine ⟨pos,Nat.le_trans q limit.1,Nat.le_trans q limit.2.2,j,?_⟩
  exact (correspondence _ _ _ _ f _ _).mp ⟨r,m,by
    simp [Form.allows] at p ⊢
    omega⟩

theorem identity {x r} (h : hearClaim x=some r) :
    let e := x.demand
    let b := x.file.relation
    e.what.sender=b.debt.creditor ∧ e.what.against=b.additional ∧
    main b b.debt.creditor b.debt.debtor=true ∧
    additional .citation b e.what.sender e.what.against e.time=true ∧
    main b e.what.sender e.what.against=false ∧
    e.what.principalCall=x.file.history.request.uid ∧ e.what.debt=b.debt.key := by
  obtain ⟨k,⟨_,f,m⟩,_⟩ := (hearing ..).mp h
  obtain ⟨_,_,_,_,w,_⟩ := (found_iff _ _ _ _ f _ _).mp m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g,_⟩ := w
  obtain ⟨_,a,b,z,d,_⟩ := ((examine_iff ..).mp ((Prefix.current ..).mp k).2.2.2).1
  have base : Established .citation x.file.relation x.demand.time := by
    obtain ⟨x1,x2,x3,x4,_,x6,x7,x8⟩ := g
    obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := ((Prefix.current ..).mp k).1
    exact ⟨x1,x2,x3,x4,pos,x6,x7,x8⟩
  have sender : x.demand.what.sender=x.file.relation.debt.creditor := a
  have recipient : x.demand.what.against=x.file.relation.additional := b
  have add : additional .citation x.file.relation x.demand.what.sender
      x.demand.what.against x.demand.time=true := by
    simp [additional,sender,recipient,source_iff,base]
  exact ⟨sender,recipient,by simp [main],add,separate _ _ _ _ _ add,d,z⟩

end Dogma.Secondary.Triangle
