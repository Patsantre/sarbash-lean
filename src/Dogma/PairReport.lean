import Dogma.PairExpenses
set_option autoImplicit false
namespace Dogma.Repeat.Common.Pair
open Life Life.Ledger Mixed Revision Integrated

structure Answer where
  a : History
  b : History
  both : List (Row × Row)
  deriving Repr, DecidableEq

def report (z : Integrated.Report) (f : Case) : Option Answer := do
  let i ← (extract z (attach f f.first)).toOption
  let j ← (extract z (attach f f.second)).toOption
  if f.first.source=f.second.source ∨ before i.second j.second ≠ true then none
  else
    let a := Common.collect z (attach f f.first) i
    let b := Common.collect z (attach f f.second) j
    some ⟨a,b,joined f a b⟩

def examine (i : Integrated.Request) (v : Policy) (f : Case) :=
  (Public.evaluate (.prior i v) : Except Integrated.Error Integrated.Report).toOption.bind
    (fun z => report z f)

def From (z : Integrated.Report) (s : Supplement) (h : History) :=
  extract z s=.ok h.e ∧ h=Common.collect z s h.e

theorem report_iff (z f d) :
    report z f=some d ↔
    From z (attach f f.first) d.a ∧ From z (attach f f.second) d.b ∧
    f.first.source ≠ f.second.source ∧ before d.a.e.second d.b.e.second=true ∧
    d.both=joined f d.a d.b := by
  constructor
  · unfold report
    simp only [bind,Option.bind]
    cases l : extract z (attach f f.first) with
    | error => simp [Except.toOption]
    | ok a =>
      cases r : extract z (attach f f.second) with
      | error => simp [Except.toOption]
      | ok b =>
        simp only [Except.toOption]
        split
        · simp
        · rename_i g
          simp at g
          rintro h
          cases h
          exact ⟨⟨l,rfl⟩,⟨r,rfl⟩,g.1,g.2,rfl⟩
  · rintro ⟨⟨l,t⟩,⟨r,s⟩,n,k,h⟩
    simp only [report,l,r,Except.toOption,bind,Option.bind,n,k,ne_eq,not_true,or_self,if_false,
      Option.some.injEq]
    rw [← t,← s,← h]

theorem examine_iff (i v f d) :
    examine i v f=some d ↔ ∃ z, Integrated.Recorded i z ∧ z.passes v=true ∧
    From z (attach f f.first) d.a ∧ From z (attach f f.second) d.b ∧
    f.first.source ≠ f.second.source ∧ before d.a.e.second d.b.e.second=true ∧
    d.both=joined f d.a d.b := by
  have a (z) : (From z (attach f f.first) d.a ∧ From z (attach f f.second) d.b ∧
      f.first.source ≠ f.second.source ∧ before d.a.e.second d.b.e.second=true ∧
      d.both=joined f d.a d.b) ↔ report z f=some d := (report_iff ..).symm
  simp only [a]
  simp only [examine,Public.prior,← and_assoc,← Integrated.graph]
  cases e : Integrated.evaluate i v <;> simp [e,Except.toOption]

theorem matchSource (z s h) (ok : From z s h) :
    duty z s.discharge=some h.e.obligation ∧
      h.e.second.id=s.source ∧ h.e.claim.source=s.source ∧
      h.e.claim.holder=h.e.obligation.surety ∧ h.e.claim.debtor=h.e.obligation.debtor ∧
      h.e.second.debt=h.e.obligation.paid.debt := by
  have g := ok.1
  simp only [extract,bind,Except.bind,pure,Except.pure] at g
  split at g <;> try contradiction
  split at g <;> try contradiction
  split at g <;> try contradiction
  next good =>
    split at g <;> try contradiction
    simp only [Bool.or_eq_true,bne_iff_ne,not_or,ne_eq,Decidable.not_not] at good
    obtain ⟨⟨⟨⟨d,c⟩,p⟩,a⟩,b⟩ := good
    rw [← Except.ok.inj g]
    exact ⟨by assumption,a,b.trans a,c,d,p⟩

theorem oneDuty (i v f d) (ok : examine i v f=some d) :
    d.a.e.obligation=d.b.e.obligation ∧ d.a.e.claim.source≠d.b.e.claim.source ∧
    d.a.e.claim.holder=d.b.e.claim.holder ∧ d.a.e.claim.debtor=d.b.e.claim.debtor ∧
    d.a.e.second.debt=d.b.e.second.debt ∧
    (∀ x y, (x,y) ∈ d.both ↔ Fits f d.a d.b x y) := by
  obtain ⟨z,_,_,l,r,n,_,eq⟩ := (examine_iff ..).mp ok
  obtain ⟨a,_,u,h,k,m⟩ := matchSource _ _ _ l
  obtain ⟨b,_,t,h',k',m'⟩ := matchSource _ _ _ r
  have same := Option.some.inj (a.symm.trans b)
  rw [eq,u,t,h,k,h',k',m,m',same]
  exact ⟨rfl,n,rfl,rfl,rfl,joined_iff _ _ _⟩
end Dogma.Repeat.Common.Pair
