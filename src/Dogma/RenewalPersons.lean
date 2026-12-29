import Dogma.RenewalStatement



set_option autoImplicit false
namespace Dogma.Renewal.Persons
open Security.Statement (History matched remainder)
inductive Identity where | sameRoles | samePeople deriving Repr, DecidableEq

def aligned (p : Pact) :=
  p.first.b.debtor=p.second.b.debtor ∧ p.first.b.creditor=p.second.b.creditor
def swapped (p : Pact) :=
  p.first.b.debtor=p.second.b.creditor ∧ p.first.b.creditor=p.second.b.debtor

def terms (r : Reading) (p : Pact) (t : Moment) :=
  let a := p.first.b
  let b := p.second.b
  a.debtor != a.creditor && a.key != b.key && decide (0<a.units ∧ 0<b.units) &&
    p.effective.through t && agrees p a.debtor p.fromDebtor && agrees p a.creditor p.fromCreditor &&
    p.form && p.essential && !p.barred && !p.unsuitable && sufficient r p.first p.second

def TermsMet (r : Reading) (p : Pact) (t : Moment) :=
  p.first.b.debtor≠p.first.b.creditor ∧ p.first.b.key≠p.second.b.key ∧
  0<p.first.b.units ∧ 0<p.second.b.units ∧ p.effective.through t=true ∧
  Will p p.first.b.debtor p.fromDebtor ∧ Will p p.first.b.creditor p.fromCreditor ∧
  p.form=true ∧ p.essential=true ∧ p.barred=false ∧ p.unsuitable=false ∧
  Different p.first p.second ∧ (r=.strict → p.first.kind≠p.second.kind)

def accepted (mode : Identity) (r : Reading) (p : Pact) (t : Moment) :=
  let a := p.first.b
  let b := p.second.b
  terms r p t && ((a.debtor==b.debtor && a.creditor==b.creditor) ||
    mode == .samePeople && a.debtor==b.creditor && a.creditor==b.debtor)

theorem accepted_iff (v r p t) :
    accepted v r p t=true ↔ TermsMet r p t ∧ (aligned p ∨ v=.samePeople ∧ swapped p) := by
  have h : terms r p t=true ↔ TermsMet r p t := by
    simp [terms,TermsMet,will,meaning,and_assoc]
  simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,h,beq_iff_eq,aligned,swapped,and_assoc]

theorem former (r p t) : accepted .sameRoles r p t=renew r p t := by
  apply Bool.eq_iff_iff.mpr
  simp [accepted_iff,qualifies,TermsMet,Common,aligned,and_assoc,and_comm,and_left_comm]

theorem conflict (r p t) : accepted .samePeople r p t ≠ accepted .sameRoles r p t ↔
    TermsMet r p t ∧ swapped p := by
  have no (h : TermsMet r p t) (x : swapped p) (a : aligned p) : False :=
    h.1 (a.1.trans x.2.symm)
  rw [ne_eq,Bool.eq_iff_iff,accepted_iff,accepted_iff]
  simp only [true_and,and_true,show Identity.sameRoles ≠ Identity.samePeople by decide,false_and,or_false]
  constructor
  · intro d
    by_cases h : TermsMet r p t ∧ swapped p
    · exact h
    exact False.elim (d ⟨fun ⟨q,w⟩ => ⟨q,w.resolve_right fun a => h ⟨q,a⟩⟩,
      fun ⟨q,w⟩ => ⟨q,Or.inl w⟩⟩)
  rintro ⟨q,w⟩ d
  exact no q w (d.mp ⟨q,Or.inr w⟩).2



def balance (h : History) (v : Identity) (r : Reading) (p : Pact) (t : Moment) :=
  if matched h p && p.effective.through t then
    some (if accepted v r p t then p.second else p.first) else none

theorem previous (h r p t) (ok : matched h p=true) (date : p.effective.through t=true) :
    ((balance h .sameRoles r p t).toList) = enforce p (effect r p t .noOther) := by
  cases u : renew r p t <;> simp [balance,former,ok,date,effect,u,enforce,Option.toList]

theorem displaced (h v r p t) :
    (∃ b, balance h v r p t=some b ∧ b.b.key≠p.first.b.key) ↔
      matched h p=true ∧ TermsMet r p t ∧ (aligned p ∨ v=.samePeople ∧ swapped p) := by
  cases a : accepted v r p t
  · have no := mt (accepted_iff v r p t).mpr (by simp [a])
    cases b : matched h p <;> cases e : p.effective.through t <;> simp [balance,b,e,a,no]
  · obtain ⟨x,u⟩ := (accepted_iff ..).mp a
    have e := x.2.2.2.2.1
    have key : p.second.b.key ≠ p.first.b.key := Ne.symm x.2.1
    cases b : matched h p <;> simp [balance,b,e,a,x,u,key]

theorem amount {h v r p t b} (a : balance h v r p t=some b) :
    0<p.first.b.units ∧ p.first.b.units+Security.Statement.amount h p=h.original.b.units := by
  unfold balance at a
  split at a
  · rename_i u
    have z := remainder h p ((Bool.and_eq_true ..).mp u).1
    exact ⟨z.1,z.2.1⟩
  contradiction
end Dogma.Renewal.Persons
