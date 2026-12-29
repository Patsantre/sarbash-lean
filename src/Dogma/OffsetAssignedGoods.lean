import Dogma.AssignmentPostingTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Verified.Produce



theorem otherAmount {v r f n t cut s z}
    (ok : report v r f n t cut = .ok (.posted s z)) (q : Nat) (positive : 0 < q)
    (lim : Within r (proposed f t (unused f) q)) :
    ∃ y, report v r f (proposed f t (unused f) q) t cut = .ok (.posted s y) ∧
      y.cash+s.prior.b.units+y.left+y.net = f.price.initial.b.units ∧
      y.counter+y.net = f.counter.b.units ∧ 0 < y.net ∧ y.net ≤ q := by
  obtain ⟨sep,_,_,_,k⟩ := (posted_iff ..).mp ok
  obtain ⟨y,hy⟩ := reissue k (unused f) q positive
  have d := ((book_iff ..).mp hy).2.2.1
  have a := (posted_iff ..).mpr
    ⟨sep,spare ..,(timely_iff ..).mpr (fun _ => ⟨(born d).1,mature d⟩),lim,hy⟩
  exact ⟨_,a,(preserving a).2.2⟩

theorem sameKind {v r f n t cut s z}
    (ok : report v r f n t cut = .ok (.posted s z))
    (grade : Key) (h : f.price.initial.b.object = .thing grade) :
    f.counter.b.object = .thing grade ∧ f.counter.fungible=true ∧ f.genericThing=true := by
  obtain ⟨⟨a,b⟩,c,_⟩ := preserving ok
  rw [c,h] at a
  exact ⟨a,by simpa [a] using b⟩

open Trial Forms
def balance (f : File) (q : Nat) (c : Controls := {}) :=
  (decideAt f (statement q) c).map fun
  | .posted s z => some (s.prior.b.units,z.left,z.counter,z.net)
  | _ => none

theorem harvest :
    balance grain 40 = .ok (some (0,60,10,40)) ∧
    balance grain 70 = .ok (some (0,50,0,50)) ∧
    balance grainPart 40 {checks:=allowed} = .ok (some (40,20,10,40)) ∧
    balance grainPart 40 = .error .requiresDecision ∧
    balance grain 40 (cap 39) = .ok none ∧ balance grain 39 (cap 39) = .ok (some (0,61,11,39)) ∧
    balance {grain with genericThing:=false} 40 = .ok none ∧
    balance (goods (.thing 1) (.thing 2) true true) 40 = .ok none ∧
    balance (goods (.thing 1) (.thing 1) true false) 40 = .ok none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Triangle.ByAssignment.Current.Verified.Produce
