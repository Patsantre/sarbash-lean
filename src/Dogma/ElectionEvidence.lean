import Dogma.ElectionArchive
set_option autoImplicit false
namespace Dogma.Alternative

theorem inOrder (x l u) (k : x.what.way=.written l) (r : l.arrival=some u) :
    coherent x=true ↔ l.sent.through u=true := by
  simp [coherent,k,r,Option.all]

theorem failedDates (v a t xs x l u)
    (m : x∈xs) (k : x.what.way=.written l) (r : l.arrival=some u)
    (bad : u.earlier l.sent=true) :
    state v a t xs=none := by
  have e : xs.all coherent=false := by
    rw [← Bool.not_eq_true,List.all_eq_true]
    intro all
    have f := (inOrder _ _ _ k r).mp (all x m)
    simp only [Moment.through_iff,Moment.before_iff] at f bad
    omega
  simp [state,e]

theorem sentAndChosen (v a t x l)
    (k : x.what.way=.written l) (yes : Effective v a t x)
    (rule : v.checkAtSending=true) :
    x.what.actor=beforeChoice v.reading a l.sent ∧
    x.what.actor=beforeChoice v.reading a x.time := by
  obtain ⟨_,_,_,_,atEffect,_,_,z⟩ := yes
  simp only [Expressed,k] at z
  exact ⟨z.2.1 rule,atEffect⟩

def strict : View := {checkAtSending:=true}
def lead (p : Nat) := letter 1 20 10 (cookies 7) ⟨8,p⟩ (some ⟨8,4⟩)
def broken (v : Counting) := letter 1 10 20 (cookies 7) ⟨8,3⟩ (some ⟨8,2⟩) v

theorem timings :
    result {} bake cut [broken .reached]=none ∧
    result {count:=.sent} bake cut [broken .sent]=none ∧
    can {count:=.sent} bake cut (broken .sent)=false ∧
    result {count:=.sent} bake cut [packet 1 .sent]=some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [lead 2]=some (.claim (owes bake (cookies 7))) ∧
    result strict bake cut [lead 2]=some (.selectOne 20) ∧
    result strict bake cut [lead 3]=some (.selectOne 20) ∧
    result strict bake cut [lead 4]=some (.claim (owes bake (cookies 7))) ∧
    result {} bake cut [lead 2,act8]=some (.claim (owes bake (cookies 7))) ∧
    result strict bake cut [lead 2,act8]=some (.claim (owes bake (cookies 8))) ∧
    result strict bake cut [hand 1 7 8 3]=some .discharged ∧
    result strict bake cut [act7 3]=some (.claim (owes bake (cookies 7))) := by
  repeat' first | apply And.intro | rfl

end Dogma.Alternative
