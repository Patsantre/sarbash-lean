import Dogma.Forfeit
set_option autoImplicit false
namespace Dogma.Forfeit
open Redress
open Obligations.Penalty (Tariff Violations)

structure History where
  title : Title
  start : Nat
  observe : Moment
  view : Fault.View
  strength : Fault.Strength
  day : Nat → Day



abbrev Choice := Nat → Bool
def checked (h : History) (w : Choice) (d : Nat) :=
  let p := h.day d
  p.file.breach.event.day==d && p.file.breach.event.through h.observe &&
    (status h.view h.strength h.title p h.observe).allows (w d)

def good (h : History) (w : Choice) : Nat → Bool
  | 0 => true
  | n+1 => good h w n && checked h w (h.start+n)

def Matches (h : History) (w : Choice) (n : Nat) :=
  ∀ d, h.start≤d → d<h.start+n →
    (h.day d).file.breach.event.day=d ∧ (h.day d).file.breach.event.through h.observe=true ∧
    w d ∈ (status h.view h.strength h.title (h.day d) h.observe).options

theorem good_iff (h w n) : good h w n=true ↔ Matches h w n := by
  induction n with
  | zero =>
    constructor
    · intro _ d p q; omega
    · intro; rfl
  | succ n ih =>
    rw [good,Bool.and_eq_true,ih]
    simp only [checked,Bool.and_eq_true,beq_iff_eq,and_assoc,Matches,Evidence.option_iff]
    constructor
    · rintro ⟨a,b⟩ d lo hi
      by_cases e : d=h.start+n
      · subst d; exact b
      exact a d lo (by omega)
    intro z
    exact ⟨fun d lo hi => z d lo (by omega),z (h.start+n) (by omega) (by omega)⟩

def line (h : History) (w : Choice) (d : Nat) (s : Violations) : Violations :=
  if w d then ⟨true,s.baseSum+(h.day d).base⟩ else s

def totals (h : History) (w : Choice) : Nat → Violations
  | 0 => ⟨false,0⟩
  | n+1 => line h w (h.start+n) (totals h w n)

theorem occurred (h w n) :
    (totals h w n).occurred=true ↔ ∃ d, h.start≤d ∧ d<h.start+n ∧ w d=true := by
  induction n with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨d,lo,hi,_⟩; omega
  | succ n ih =>
    have step : (totals h w (n+1)).occurred=true ↔
        (totals h w n).occurred=true ∨ w (h.start+n)=true := by
      cases z : w (h.start+n) <;> simp [totals,line,z]
    rw [step,ih]
    constructor
    · rintro (⟨d,lo,hi,z⟩|z)
      · exact ⟨d,lo,by omega,z⟩
      exact ⟨_,by omega,by omega,z⟩
    rintro ⟨d,lo,hi,z⟩
    by_cases e : d=h.start+n
    · subst d; exact Or.inr z
    exact Or.inl ⟨d,lo,by omega,z⟩

def due (t : Tariff) (s : Violations) :=
  if s.occurred then t.scaledAt s.baseSum else 0

def bill (h : History) (w : Choice) (n : Nat) :=
  if good h w n then some (due h.title.chosen.tariff (totals h w n)) else none

theorem bill_iff (h w n z) : bill h w n=some z ↔
    Matches h w n ∧
    (if (totals h w n).occurred then h.title.chosen.tariff.scaledAt (totals h w n).baseSum else 0)=z := by
  rw [← good_iff]
  cases e : good h w n <;> simp [bill,e,due]

theorem once (h w n f) (ht : h.title.chosen.tariff=⟨f,0,none⟩) (a : 0<f) :
    bill h w n=some (10000*f) ↔ Matches h w n ∧ ∃ d, h.start≤d ∧ d<h.start+n ∧ w d=true := by
  rw [bill_iff,ht,← occurred]
  cases (totals h w n).occurred <;> simp [uncapped] <;> omega

theorem mapped {α β : Type} (xs : List α) (f : α → Option β) (x : β) :
    x ∈ xs.filterMap f ↔ ∃ w ∈ xs, f w=some x := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons a xs ih =>
    cases e : f a <;> simp [List.filterMap,e,ih,eq_comm (a:=x)]

def paths (h : History) (ws : List Choice) (n : Nat) :=
  ws.filterMap fun w => bill h w n

theorem paths_iff (h ws n z) : z ∈ paths h ws n ↔
    ∃ w ∈ ws, Matches h w n ∧ due h.title.chosen.tariff (totals h w n)=z := by
  simp only [paths,mapped,bill_iff,due]


def known (h : History) (w : Choice) : Obligations.Penalty.Incident Key Person :=
  ⟨h.title.obligation.key,h.title.obligation.debtor,h.title.obligation.creditor,
   .contract,fun d => some (h.day d).base,fun d => if w d then .liable else .excused⟩

theorem rangeNext (n : Nat) : List.range (n+1)=List.range n ++ [n] := by
  have aux (j : Nat) (xs : List Nat) : List.range.loop j xs=List.range j ++ xs := by
    induction j generalizing xs with
    | zero => rfl
    | succ j ih =>
      change List.range.loop j (j::xs)=List.range.loop j [j] ++ xs
      rw [ih (j::xs),ih [j],List.append_assoc]
      rfl
  exact aux n [n]

theorem agrees (h w lastDay) :
    (known h w).bases ⟨h.start,none⟩ lastDay false=totals h w (lastDay+1-h.start) := by
  unfold Obligations.Penalty.Incident.bases
  simp only [Option.elim]
  generalize lastDay+1-h.start=n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rangeNext,List.foldl_append,ih,List.foldl_cons]
    cases e : w (h.start+n) <;> simp [known,totals,line,e]
end Dogma.Forfeit
