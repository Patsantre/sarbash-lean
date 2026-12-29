import Dogma.RankBanks
import Dogma.DebtorPriority


set_option autoImplicit false
namespace Dogma.Rank.Series.Movement

def distinct (es : List Entry) (t : Moment) (a : Item Pursuit) :=
  (visible es t).all fun e => e.cash.uid != a.uid && e.cash.time != a.time

def violation (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :
    Option (Item Pursuit) → Option Bool
  | none => some false
  | some a =>
    if a.time.through t then
      if distinct es t a then
        (blocks v c es a.time a.what).map (fun f => a.deal==c.junior.deal && f)
      else none
    else some false

def review (v : Measure) (c : Pact) (es : List Entry) (t : Moment) (a : Option (Item Pursuit)) := do
  let y ← result v c es t
  let f ← violation v c es t a
  pure (y,f)

theorem parallel (v c es t a z f) : review v c es t a=some (z,f) ↔
    result v c es t=some z ∧ violation v c es t a=some f := by
  simp [review,Option.bind_eq_some]

theorem independent (v c es t a z f a' z' f')
    (h : review v c es t a=some (z,f)) (h' : review v c es t a'=some (z',f')) : z=z' :=
  Option.some.inj (((parallel ..).mp h).1.symm.trans ((parallel ..).mp h').1)

theorem passive (v c es t z) :
    review v c es t none=some (z,false) ↔ live c=true ∧
    Trace.Admissible ((visible es t).map Entry.cash) ∧
    ∃ b, Sequence v c zero (visible es t) b ∧ showBook c b=z := by
  simp only [parallel,violation,issued,and_true]

theorem direct (v c es t a) : violation v c es t (some a)=some true ↔
    a.time.through t=true ∧
    (∀ e ∈ visible es t, e.cash.uid≠a.uid ∧ e.cash.time≠a.time) ∧
    live c=true ∧ Trace.Admissible ((visible es a.time).map Entry.cash) ∧
    ∃ b, Sequence v c zero (visible es a.time) b ∧ a.deal=c.junior.deal ∧
      a.what.initiator=c.junior.creditor ∧ a.what.requestedFrom=c.junior.debtor ∧
      a.what.underKey=c.junior.key ∧ 0<exposed v c b a.what.keep := by
  simp only [violation,distinct,blocks,Option.map_map,Option.map_eq_some',Function.comp_apply,
    read_iff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,bne_iff_ne,and_assoc]
  split
  · rename_i h; split
    · rename_i k
      simp only [h,k,true_and]
      rw [Option.map_eq_some']
      simp only [Function.comp_apply,read_iff,Bool.and_eq_true,beq_iff_eq,
        decide_eq_true_eq,and_assoc]
      exact ⟨fun ⟨b,l,o,u,m⟩ => ⟨k,l,o,b,u,m⟩,
        fun ⟨_,l,o,b,u,m⟩ => ⟨b,l,o,u,m⟩⟩
    · rename_i k; simp [k]
  · rename_i k; simp [k]

theorem agent (v c es t a x) : violation v c es t
    (some {a with what:={a.what with actingThrough:=x}})=violation v c es t (some a) := rfl

end Dogma.Rank.Series.Movement
