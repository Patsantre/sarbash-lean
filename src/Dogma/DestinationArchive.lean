import Dogma.DesignationCases


set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Dogma.Destination.Archive

def known : Nat → Evidence | 0 => .no | 1 => .yes | _ => .unknown

def advice (phase heard : Nat) : Message :=
  {note 8 with
    sent:=if phase == 1 then ⟨40,4⟩ else ⟨40,5⟩,
    prompt:=if phase == 4 then .unknown else if phase == 3 then .no else .yes,
    heard:=known heard}

def oldDebts := [debt 7 60 1 (some 5),debt 8 40 2 (some 8)]

def remaining (phase heard n : Nat) :=
  let x := report extended (paid n) oldDebts (.only (advice phase heard)) usual
  if x.unresolved.isSome then none else some (60-credited x.rows 7)

def insured (a b : Bool) (n : Nat) :=
  let xs := [debt 7 60 1 (some 8) a,debt 8 40 2 (some 5) b]
  let x := best xs extended usual n
  if x.unresolved.isSome then none else some (credited x.rows 8)



def cautious (a b n : Nat) : Option Nat :=
  if a < 2 ∧ b < 2 then insured (a == 1) (b == 1) n else none

def alternatives (a b n : Nat) :=
  (known a).options.bind fun v => (known b).options.map fun w => insured v w n

theorem alternatives_iff (a b n : Nat) (x : Option Nat) :
    x ∈ alternatives a b n ↔ ∃ v w, (known a).allows v = true ∧
      (known b).allows w = true ∧ insured v w n = x := by
  simp only [alternatives,Joint.collect,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨v,h,w,g,u⟩ => ⟨v,w,h,g,u⟩,fun ⟨v,w,h,g,u⟩ => ⟨v,h,w,g,u⟩⟩

def three := [debt 7 60 1 (some 5),debt 8 40 2 (some 5),debt 9 100 3 (some 5)]
def held (n : Nat) := match divide n three with
  | some xs => n-spent xs
  | none => n

theorem exact_hold (n : Nat) :
    (held n = 0 ∧ ∃ xs, Proper n three xs) ∨
    (held n = n ∧ ¬∃ xs, Proper n three xs) := by
  unfold held
  cases u : divide n three with
  | none =>
    right
    exact ⟨rfl,fun ⟨x,m⟩ => by rw [← divide_iff,u] at m; cases m⟩
  | some xs =>
    left
    exact ⟨by simp [(full_cost _ _ _ u).1],xs,(divide_iff _ _ _).mp u⟩

theorem uncertainty :
    remaining 1 0 30 = some 30 ∧ remaining 1 1 30 = some 60 ∧
    remaining 1 2 30 = none ∧ remaining 2 1 30 = some 60 ∧
    remaining 3 2 30 = some 30 ∧ remaining 4 1 30 = none ∧
    remaining 4 0 30 = some 30 ∧
    cautious 2 0 30 = none ∧ alternatives 2 0 30 = [some 30,some 30] ∧
    cautious 2 0 70 = none ∧ alternatives 2 0 70 = [some 40,some 40] ∧
    cautious 2 1 30 = none ∧ alternatives 2 1 30 = [some 0,some 30] ∧
    cautious 2 1 70 = none ∧ alternatives 2 1 70 = [some 10,some 40] ∧
    held 0 = 0 ∧ held 1 = 1 ∧ held 10 = 0 ∧ held 50 = 0 ∧ held 51 = 51 ∧
    held 200 = 0 ∧
    amounts (best three {} usual 50) = (15,10,25,0,none) ∧
    amounts (best three {} usual 51) = (0,0,0,51,some .fraction) ∧
    (best three {} usual 0).unresolved = some .accounts ∧
    (best three {} usual 200).unresolved = some .accounts := by
  repeat' first | apply And.intro | rfl

end Dogma.Destination.Archive
