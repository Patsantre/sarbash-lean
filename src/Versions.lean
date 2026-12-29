import Proofs

set_option autoImplicit false
namespace Life.Model



structure Query where
  terms : Terms
  day : Day
  deriving Repr, DecidableEq

structure Version where
  events : List Event
  through : Option Day
  rules : Rules
  deriving Repr, DecidableEq

def Query.input (q : Query) (v : Version) : Input :=
  ⟨⟨q.terms,q.day,v.events⟩,v.through,v.rules⟩

def alternatives (q : Query) (vs : List Version) :=
  vs.map (fun v => (v,evaluate (q.input v)))

theorem alternatives_exact (q : Query) (vs : List Version) (v : Version)
    (r : Except Error Answer) :
    (v,r) ∈ alternatives q vs ↔ v ∈ vs ∧ evaluate (q.input v) = r := by
  simp [alternatives]
  constructor
  · rintro ⟨_,m,rfl,h⟩; exact ⟨m,h⟩
  · rintro ⟨m,h⟩; exact ⟨v,m,rfl,h⟩

theorem noDroppedRows (q : Query) (vs : List Version) :
    (alternatives q vs).map Prod.fst = vs := by
  induction vs <;> simp_all [alternatives,List.map_map,Function.comp_def]

abbrev Question (α : Type) := Answer → Option α

def read {α : Type} (q : Query) (ask : Question α) (v : Version) : Option α :=
  (evaluate (q.input v)).toOption.bind ask

def common {α : Type} [DecidableEq α] (q : Query) (ask : Question α) :
    List Version → Option α
  | [] => none
  | v :: vs =>
    match read q ask v with
    | none => none
    | some x =>
      if vs.all (fun u => decide (read q ask u = some x)) then some x else none

def Supports {α : Type} (q : Query) (ask : Question α) (v : Version) (x : α) : Prop :=
  ∃ a, Derivation (q.input v) a ∧ ask a = some x

variable {α β : Type} {q : Query} {ask : Question α} {vs ws : List Version} {x : α}

theorem read_iff {v : Version} : read q ask v = some x ↔ Supports q ask v x := by
  simp only [Supports,← graph,read]
  cases evaluate (q.input v) <;> simp [Except.toOption]

theorem common_iff [DecidableEq α] : common q ask vs = some x ↔
    vs ≠ [] ∧ ∀ v ∈ vs, Supports q ask v x := by
  simp only [← read_iff]
  cases vs with
  | nil => simp [common]
  | cons v vs =>
    rw [common]
    cases h : read q ask v with
    | none => simp [h]
    | some y =>
      by_cases e : y = x
      · subst x; simp [h,List.all_eq_true]
      · simp [h,e]

theorem refine_nonempty [DecidableEq α] (stable : common q ask vs = some x)
    (sub : ∀ v ∈ ws, v ∈ vs) (ne : ws ≠ []) : common q ask ws = some x :=
  common_iff.mpr ⟨ne,fun v m => (common_iff.mp stable).2 v (sub v m)⟩

theorem compatible [DecidableEq α] {y : α} (a : common q ask vs = some x)
    (b : common q ask ws = some y) (meet : ∃ v ∈ vs, v ∈ ws) : x = y := by
  obtain ⟨v,m,n⟩ := meet
  exact Option.some.inj ((read_iff.mpr ((common_iff.mp a).2 v m)).symm.trans
    (read_iff.mpr ((common_iff.mp b).2 v n)))

theorem disagreement [DecidableEq α] {v w : Version} {y : α}
    (m : v ∈ vs) (n : w ∈ vs) (a : read q ask v = some x)
    (b : read q ask w = some y) (split : x ≠ y) : common q ask vs = none := by
  cases h : common q ask vs with
  | none => rfl
  | some z =>
    have k := (common_iff.mp h).2
    exact False.elim (split (Option.some.inj
      (a.symm.trans ((read_iff.mpr (k v m)).trans ((read_iff.mpr (k w n)).symm.trans b)))))

theorem gap [DecidableEq α] {v : Version} (m : v ∈ vs)
    (missing : read q ask v = none) : common q ask vs = none := by
  cases h : common q ask vs with
  | none => rfl
  | some z =>
    have k := read_iff.mpr ((common_iff.mp h).2 v m)
    rw [missing] at k; contradiction

def together (u : Question α) (v : Question β) : Question (α × β) :=
  fun a => do return (← u a, ← v a)


theorem joint [DecidableEq α] [DecidableEq β] {other : Question β} {y : β} :
    common q (together ask other) vs = some (x,y) ↔
      common q ask vs = some x ∧ common q other vs = some y := by
  simp only [common_iff]
  constructor
  · rintro ⟨ne,h⟩
    have both (v) (m : v ∈ vs) : Supports q ask v x ∧ Supports q other v y := by
      obtain ⟨a,d,e⟩ := h v m
      cases h₁ : ask a <;> cases h₂ : other a <;> simp [together,h₁,h₂] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨⟨a,d,h₁⟩,⟨a,d,h₂⟩⟩
    exact ⟨⟨ne,fun v m => (both v m).1⟩,⟨ne,fun v m => (both v m).2⟩⟩
  · rintro ⟨⟨ne,h⟩,_,k⟩
    refine ⟨ne,?_⟩
    intro v m
    obtain ⟨a,d,ha⟩ := h v m
    obtain ⟨b,f,hb⟩ := k v m
    have e := Except.ok.inj (((graph _ _).mpr d).symm.trans ((graph _ _).mpr f))
    subst b
    exact ⟨a,d,by simp [together,ha,hb]⟩


def Robust (t : Query) (u : Question α) (possible : Version → Prop) (z : α) : Prop :=
  (∃ v, possible v) ∧ ∀ v, possible v → Supports t u v z

theorem robustRefinement {large small : Version → Prop} (h : Robust q ask large x)
    (sub : ∀ v, small v → large v) (ne : ∃ v, small v) : Robust q ask small x :=
  ⟨ne,fun v m => h.2 v (sub v m)⟩

theorem finiteRobust [DecidableEq α] : common q ask vs = some x ↔
    Robust q ask (fun v => v ∈ vs) x := by
  have e : vs ≠ [] ↔ ∃ v, v ∈ vs := by
    cases vs with
    | nil => simp
    | cons v _ => exact ⟨fun _ => ⟨v,by simp⟩,fun _ => by simp⟩
  rw [common_iff,e]; rfl

def amount : Question Money := fun a => some a.book.remaining
def oldCover : Question Bool := fun a => a.security.original.cover.value
def newCover : Question Bool := fun a => a.security.incoming.cover.value
def oldCap : Question Money := fun a => a.oldEstimate.certain
def newCap : Question Money := fun a => a.newEstimate.certain
def atCall : Question Bool := fun a => a.call.bind Hearing.within
def oldParty : Question Bool := fun a => a.transfer.original
def newParty : Question Bool := fun a => a.transfer.incoming
def mode : Question Transfer.Mode := fun a => a.transfer.mode?
def oldAmount : Question Money := fun a => a.original.asPrimary
def newAmount : Question Money := fun a => a.incoming.asPrimary
def criterion : Question Bool := fun a => a.transfer.comparison?.bind Transfer.Clauses.enlarged

end Life.Model
