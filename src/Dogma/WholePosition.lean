import Dogma.StatutoryDebtTests
import Obligations.ContractPosition
set_option autoImplicit false
namespace Dogma.Whole

structure PartyChange where
  deal : Deal
  first : Person
  other : Person
  incoming : Person
  moment : Moment
  deriving Repr, DecidableEq

structure Done where
  source : Bond
  successor : Person
  whenAt : Moment
  deriving Repr, DecidableEq

def PartyChange.assigns (s : PartyChange) (b : Bond) :=
  b.creditor==s.first && b.debtor==s.other
def PartyChange.assumes (s : PartyChange) (b : Bond) :=
  b.debtor==s.first && b.creditor==s.other
def next (s : PartyChange) (b : Bond) :=
  Cession.replace b (if s.assigns b then .creditor else .debtor) s.incoming




def full (s : PartyChange) (xs : List Bond) (done : List Done) :=
  s.first != s.other && s.incoming != s.other && s.incoming != s.first &&
  Many.distinct (xs.map Bond.key) && Many.distinct (done.map (fun a => a.source.key)) &&
  xs.any s.assigns && xs.any s.assumes &&
  xs.all (fun b => b.deal==s.deal && (s.assigns b || s.assumes b) &&
      decide (Done.mk b s.incoming s.moment ∈ done)) &&
  done.all fun a => decide (a.source ∈ xs) && a.successor==s.incoming && a.whenAt==s.moment

def Complete (s : PartyChange) (xs : List Bond) (done : List Done) :=
  s.first ≠ s.other ∧ s.incoming ≠ s.other ∧ s.incoming ≠ s.first ∧
  Many.Distinct (xs.map Bond.key) ∧ Many.Distinct (done.map (fun a => a.source.key)) ∧
  (∃ b ∈ xs, b.creditor=s.first ∧ b.debtor=s.other) ∧
  (∃ b ∈ xs, b.debtor=s.first ∧ b.creditor=s.other) ∧
  (∀ b ∈ xs, b.deal=s.deal ∧
    ((b.creditor=s.first ∧ b.debtor=s.other) ∨ (b.debtor=s.first ∧ b.creditor=s.other)) ∧
    Done.mk b s.incoming s.moment ∈ done) ∧
  (∀ a ∈ done, a.source ∈ xs ∧ a.successor=s.incoming ∧ a.whenAt=s.moment)

theorem full_iff (s : PartyChange) (xs : List Bond) (done : List Done) :
    full s xs done=true ↔ Complete s xs done := by
  simp [full,Complete,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,Many.distinct_iff,
    PartyChange.assigns,PartyChange.assumes,and_assoc]

def position (s : PartyChange) (xs : List Bond) (done : List Done) :=
  if full s xs done then some (xs.map (next s)) else none

theorem image (s : PartyChange) (xs ys : List Bond) (done : List Done) (v : Bond)
    (ok : position s xs done=some ys) :
    v ∈ ys ↔ ∃ b ∈ xs, Cession.Content b v ∧
      ((b.creditor=s.first ∧ v.creditor=s.incoming ∧ v.debtor=s.other) ∨
       (b.debtor=s.first ∧ v.debtor=s.incoming ∧ v.creditor=s.other)) := by
  unfold position at ok
  split at ok
  · next h =>
    have g := (full_iff _ _ _).mp h
    have ne := g.1
    cases Option.some.inj ok
    rw [List.mem_map]
    apply exists_congr;intro b
    apply and_congr_right;intro w
    have side := (g.2.2.2.2.2.2.2.1 b w).2.1
    rcases side with ⟨x,y⟩ | ⟨x,y⟩ <;>
      simp [next,PartyChange.assigns,x,y,ne,Ne.symm ne,Cession.replace_iff,and_comm]

  · contradiction

open Obligations.ContractTransfer
def inventory (c : Case String String String) :=
  c.source.credits.map (fun x => x.origin.claim.id) ++
    c.source.duties.map (fun x => x.source.claim.id) ++ c.source.powers.map Power.id

def transferred (c : Case String String String) (id : String) (t u : Assumption.Defence.Time) :=
  if decide (id ∈ inventory c) then
    (c.assess t u).toOption.map (fun d => d.moves id) else none

theorem member (c : Case String String String) (id : String) (t u : Assumption.Defence.Time) (b : Bool) :
    transferred c id t u=some b ↔
    id ∈ inventory c ∧ ∃ d, c.assess t u=.ok d ∧ d.moves id=b := by
  by_cases h : id ∈ inventory c <;> cases z : c.assess t u <;> simp [transferred,h,z,Except.toOption]

end Dogma.Whole
