import Dogma.OffsetFutureTests
import Dogma.OffsetBanTrials




set_option autoImplicit false
namespace Dogma.Offset.Register.Audit.Dates.Roles.Ceiling

def addressed (p : Veto.Terms) (s : Statement) :=
  (p.byParty=none ∨ p.byParty=some s.fromParty) ∧
    (p.onClaim=none ∨ p.onClaim=some s.active ∨ p.onClaim=some s.passive)

theorem ceiling (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : l.action=.net i a b n) (contract : x.2 = true) :
    ∃ f, r.acts i = some f ∧
      (addressed w.scope f.d.notice.what →
       f.d.notice.what.amount ≤ w.scope.above ∧ (n ≤ w.scope.above ∨ p.volume = .entire)) := by
  obtain ⟨e,s,k,who,c,f,_,_,_,_,_,_,entry,_,_,_,_,openAct,post,_⟩ :=
    trace _ _ _ _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ mem inside net
  refine ⟨f,entry,fun h => ?_⟩
  have small : f.d.notice.what.amount ≤ w.scope.above := by
    apply Nat.le_of_not_lt
    intro bigger
    have seen := (Veto.covers_iff ..).mpr ⟨h.1,h.2,bigger⟩
    simp [Veto.reject,Ban.terms,contract,Ban.common,seen] at openAct
  refine ⟨small,?_⟩
  have le := (Portions.debit _ _ _ _ _ ((Portions.posted_iff ..).mpr post.2.2.2.2.2)).2.2.2.2.2
  rcases le with good|all
  · have text : c.text = f.d.notice.what := post.1.2.1
    rw [text] at good
    exact Or.inl (Nat.le_trans good small)
  · exact Or.inr all

def within (k cap : Nat) (l : Line) :=
  match l.action with
  | .net _ a b n => if a=k ∨ b=k then decide (n ≤ cap) else true
  | _ => true

def each (k cap : Nat) (z : Roll) := z.lines.all (within k cap)
def total (k cap : Nat) (z : Roll) := decide (z.ledger.offset k ≤ cap)

theorem each_iff (k cap z) : each k cap z = true ↔
    ∀ l ∈ z.lines, ∀ i a b n, l.action = .net i a b n → a=k ∨ b=k → n ≤ cap := by
  rw [each,List.all_eq_true]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  cases h : l.action <;> simp [within,h]
  rename_i i a b n
  constructor
  · rintro s _ _ _ _ rfl rfl rfl rfl g
    exact s.resolve_left (fun h => g.elim h.1 h.2)
  · intro s
    by_cases u : a=k ∨ b=k
    · exact Or.inr (s i a b n rfl rfl rfl rfl u)
    · exact Or.inl ⟨fun e => u (Or.inl e),fun e => u (Or.inr e)⟩

theorem total_iff (k cap z) : total k cap z = true ↔ z.ledger.offset k ≤ cap := by
  simp [total]

open Outlook.Example Register.Tests

def check (volume : Portions.Reading) (requests : List Event) (files : Registry) :=
  let r := Ban.registry files .recipient (clause 3) (false,true)
  (explainAll .filed r {volume:=volume} requests ⟨4,1⟩).map fun z =>
    (z.ledger.offset 10,each 10 3 z,total 10 3 z,each 20 3 z,total 20 3 z,z.failure)

theorem three :
    check .entire [q] (Dates.Examples.folders (ask 3)) = some (5,false,false,false,false,none) ∧
    check .capped [q] (Dates.Examples.folders (ask 3)) = some (3,true,true,true,true,none) ∧
    check .capped [x,q] Register.Tests.source = some (5,true,false,true,false,none) ∧
    check .capped [q] (Dates.Examples.folders (ask 4)) = some (0,true,true,true,true,none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Register.Audit.Dates.Roles.Ceiling
