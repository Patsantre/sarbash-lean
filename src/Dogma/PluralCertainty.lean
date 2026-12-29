import Dogma.PluralCandidate
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Plural.External.Window
open Active
variable {α : Type} [DecidableEq α]

def toWhom (q : Point) (v : Priority) (es : List Letter) :=
  target v q.a q.d (after q.t) es

def same (q : Point) (v : Priority) (ps : List Mail.Packet) (es : List Letter)
    (read : Address → Option α) :=
  let y := read (toWhom q v es)
  if (options q (cuts q.a ps es) ps).all (fun zs => read (toWhom q v (es++zs))==y)
  then y else none

theorem sample (q v ps es) (read : Address → Option α) (a : α) :
    same q v ps es read=some a ↔ ∀ ys∈options q (cuts q.a ps es) ps,
      read (toWhom q v (es++ys))=some a := by
  simp only [same,List.all_eq_true,beq_iff_eq]
  constructor
  · split
    · next all => exact fun e ys m => (all ys m).trans e
    · intro h;contradiction
  intro k
  have orig : read (toWhom q v es)=some a := by
    simpa using k [] (omitted ..)
  rw [if_pos (fun ys m => (k ys m).trans orig.symm)]
  exact orig

theorem every (q v ps es) (read : Address → Option α) (a : α)
    (contested : read .contested=none) :
    same q v ps es read=some a ↔
      ∀ ys, Allow q ps ys → read (toWhom q v (es++ys))=some a := by
  rw [sample]
  refine ⟨?_,fun h ys m => h _ (sound _ _ _ _ m)⟩
  intro k ys m
  let xs := cuts q.a ps es
  have g : Adequate q.a ps es xs := sufficient ..
  have before : es.map (shift xs)=es := by
    have e (ys : List Letter) (h : ∀ p∈ys,p.time∈xs) : ys.map (shift xs)=ys := by
      induction ys with
      | nil => rfl
      | cons p ys ih =>
        have b := ih (fun u b => h u (List.mem_cons_of_mem p b))
        have z : shift xs p=p := by simp [shift,fixed _ _ (h p (List.mem_cons_self ..))]
        simp only [List.map_cons,b,z]
    exact e _ g.2.2.2.2.2
  have b : read (toWhom q v ((es++ys).map (shift xs)))=some a := by
    rw [List.map_append,before]
    exact k _ (offered _ _ _ _ _ g m)
  have u : toWhom q v ((es++ys).map (shift xs)) ≠ .contested := by
    intro h
    rw [h,contested] at b
    contradiction
  unfold toWhom at *
  rw [preserves _ _ _ _ _ _ (activeMap _ _ _ _ _ g m) u]
  exact b

def payment (q : Point) (v : Priority) (ps : List Mail.Packet) (es : List Letter) (k : Person) :=
  Order.agree q.t es (fun ls => same q v ps ls (effect .fixed k))

theorem byAll (q v ps es k b) :
    payment q v ps es k=some b ↔
      ∀ ys, Order.Prior q.t es ys → ∀ zs,Allow q ps zs →
        effect .fixed k (toWhom q v (ys++zs))=some b := by
  simp only [payment,Order.unanimous]
  apply forall_congr';intro ys; apply forall_congr';intro _
  exact every _ _ _ _ _ _ rfl

def named : Address → Option Address
  | .contested => none
  | p => some p

theorem fixedAddress (q v ps es a) :
    same q v ps es named=some a ↔ a≠.contested ∧
      ∀ ys,Allow q ps ys → toWhom q v (es++ys)=a := by
  have id (p : Address) : named p=some a ↔ a≠.contested ∧ p=a := by cases p <;> cases a <;> simp [named]
  rw [every _ _ _ _ _ _ rfl]
  simp only [id]
  obtain ⟨y,u⟩ : ∃ ys,Allow q ps ys := ⟨[],sound q (cuts q.a ps es) ps [] (omitted ..)⟩
  exact ⟨fun h => ⟨(h y u).1,fun e m => (h e m).2⟩,fun h e m => ⟨h.1,h.2 e m⟩⟩
end Dogma.Plural.External.Window
