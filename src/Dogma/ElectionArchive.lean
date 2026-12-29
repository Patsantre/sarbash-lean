import Dogma.BuyerChoice



set_option autoImplicit false
namespace Dogma.Alternative

def maySelect (v : View) (a : Case) (t : Moment) (xs : List Event) (p : Person) (x : Act) :=
  state v a t xs == some (.free p) && choice a 1 [x]

theorem may_iff (v : View) (a : Case) (t : Moment) (xs : List Event) (p : Person) (x : Act) :
    maySelect v a t xs p x = true ↔ Well a t xs ∧
      (∀ y ∈ xs, ¬ Effective v a t y) ∧ beforeChoice v.reading a t = p ∧ x ∈ a.acts := by
  simp only [maySelect,Bool.and_eq_true,beq_iff_eq,free_iff,one]
  exact ⟨fun ⟨⟨w,z,q⟩,_,i⟩ => ⟨w,z,q,i⟩,fun ⟨w,z,q,i⟩ => ⟨⟨w,z,q⟩,w.1,i⟩⟩

theorem closed (v : View) (a : Case) (t u : Moment) (xs ys : List Event)
    (x : Event) (p : Person) (y : Act)
    (h : state v a t xs = some (.fixed x)) (later : t.through u = true)
    (ok : Trace.Admissible (xs ++ ys)) (dates : (xs++ys).all coherent=true) : maySelect v a u (xs ++ ys) p y = false := by
  simp [maySelect,remains_fixed v a t u xs ys x h later ok dates]

def writtenAddress : Nat := 308
def proposedAddress : Nat × Nat := (308,1)

namespace Archive

def opportunity (p : Nat) :=
  if p == 10 then bake else if p == 20 then contract .creditor else contract (.outsider p)

def attempt (day form i : Nat) : Event :=
  if form == 1 then oral 1 20 10 (cookies i) day 3
  else if form == 2 then hand 1 i day 3
  else if form == 3 then oral 1 10 20 (cookies i) day 3
  else ⟨1,17,⟨day,3⟩,⟨17,30,cookies i,.oral 10 true⟩⟩

def inspect (p day form i : Nat) :=
  let a := opportunity p
  let e := attempt day form i
  match state {} a e.time [] with
  | some (.free who) => some (who,can {} a e.time e,result {} a e.time [e])
  | _ => none

def measure (p day form i : Nat) := (inspect p day form i).map Prod.fst

theorem pertinent :
    inspect 10 8 2 7 = some (10,true,some .discharged) ∧
    inspect 10 8 3 7 = some (10,true,some (.claim (owes bake (cookies 7)))) ∧
    inspect 10 8 1 7 = some (10,false,some (.selectOne 10)) ∧
    inspect 10 9 1 7 = some (20,true,some (.claim (owes bake (cookies 7)))) ∧
    inspect 10 9 2 7 = some (20,false,some (.selectOne 20)) ∧
    inspect 30 8 4 7 = some (30,true,some (.claim (owes (opportunity 30) (cookies 7)))) ∧
    inspect 30 9 2 7 = some (10,true,some .discharged) ∧
    inspect 30 9 3 7 = some (10,false,some (.selectOne 10)) ∧
    inspect 20 9 2 8 = some (10,true,some .discharged) ∧
    inspect 10 9 1 9 = some (20,false,some (.selectOne 20)) ∧
    maySelect {} bake cut [] 20 (cookies 7) = true ∧
    maySelect {} bake cut [] 20 (cookies 8) = true ∧
    award {} bake cut [] [owes bake (cookies 7)] = false := by
  repeat' first | apply And.intro | rfl

theorem only_power :
    measure 10 9 1 7 = measure 10 9 2 7 ∧ inspect 10 9 1 7 ≠ inspect 10 9 2 7 ∧
    measure 30 9 2 7 = measure 30 9 3 7 ∧ inspect 30 9 2 7 ≠ inspect 30 9 3 7 := by
  exact ⟨rfl,by decide,rfl,by decide⟩

end Archive
end Dogma.Alternative
