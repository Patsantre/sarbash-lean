import Dogma.SlotLocations
set_option autoImplicit false
namespace Dogma.Fulfilment.Slots.Parts.Places


inductive Bound (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply) :
    List Leg → List Piece → Prop where
  | done : Bound v o t ds [] []
  | finish {r rs x xs} : amount x=r.slot.units → Fits v o t ds r.slot x → FitsPlace r x →
      Bound v o t ds rs xs → Bound v o t ds (r::rs) (x::xs)
  | part {r rs x xs} : amount x<r.slot.units → Fits v o t ds (allot r.slot x) x →
      FitsPlace r x → Bound v o t ds (remaining r x::rs) xs → Bound v o t ds (r::rs) (x::xs)

theorem erasing {v o t ds rs xs} (h : Bound v o t ds rs xs) :
    Assigned v o t ds (rs.map Leg.slot) xs ∧ Routed rs xs := by
  induction h with
  | done => exact ⟨.done,.done⟩
  | finish a g b _ ih => exact ⟨.finish a g ih.1,.finish a b ih.2⟩
  | part a g b _ ih => exact ⟨.part a g ih.1,.part a b ih.2⟩

theorem shared {v o t ds rs xs} (h : Routed rs xs)
    (k : Assigned v o t ds (rs.map Leg.slot) xs) : Bound v o t ds rs xs := by
  induction h with
  | done => exact .done
  | @finish r rs x xs a g _ ih =>
    rw [List.map_cons] at k
    cases k with
    | finish _ w d => exact .finish a w g (ih d)
    | part lt _ _ => exact False.elim (Nat.ne_of_lt lt a)
  | @part r rs x xs a g _ ih =>
    rw [List.map_cons] at k
    cases k with
    | finish eq _ _ => exact False.elim (Nat.ne_of_lt a eq)
    | part _ w d => exact .part a w g (ih d)

def schedule (o : Quality.Order) (rs : List Leg) : Plan := ⟨o,rs.map Leg.slot⟩
def answer (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment)
    (o : Quality.Order) (rs : List Leg) (ds : List Reply) :=
  if visit rs (delivered p t) then Parts.answer v c p t (schedule o rs) ds else none

theorem answer_iff (v c p t o rs ds z) :
    answer v c p t o rs ds = some z ↔
    Routed rs (delivered p t) ∧ Parts.answer v c p t (schedule o rs) ds=some z := by
  unfold answer
  rw [←visit_iff]
  split <;> simp_all

def Correct (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment)
    (o : Quality.Order) (rs : List Leg) (ds : List Reply) :=
  o = p.terms ∧ (v = .quoted ∨ Sound p t ds) ∧
    Proper c (atCut v p t) t ∧ Bound v p.terms t ds rs (delivered p t)

theorem full (v c p t o rs ds) :
    Correct v c p t o rs ds ↔
      Routed rs (delivered p t) ∧ Complete v c p t (schedule o rs) ds := by
  constructor
  · rintro ⟨a,b,d,g⟩
    exact ⟨(erasing g).2,a,b,d,(erasing g).1⟩
  · rintro ⟨g,a,b,d,w⟩
    exact ⟨a,b,d,shared g w⟩

theorem proper_iff (v c p t o rs ds b) :
    answer v c p t o rs ds = some (.proper b) ↔
    Correct .quoted c p t o rs ds ∧ p.terms.claim=b := by
  rw [answer_iff,proper_basis,full,and_assoc]

theorem late_iff (v c p t o rs ds b) :
    answer v c p t o rs ds = some (.acceptedLate b) ↔
    ¬ Correct .quoted c p t o rs ds ∧ v=.accepted ∧
    Correct .accepted c p t o rs ds ∧ p.terms.claim=b := by
  rw [answer_iff,other_basis,full,full]
  exact ⟨fun ⟨a,u,d,g,j⟩ => ⟨fun w => u w.2,d,⟨a,g⟩,j⟩,
    fun ⟨u,d,⟨a,g⟩,j⟩ => ⟨a,fun w => u ⟨a,w⟩,d,g,j⟩⟩

theorem preserve (v c p t o ss ds) :
    answer v c p t o (ss.map blank) ds=Parts.answer v c p t ⟨o,ss⟩ ds := by
  have eq : schedule o (ss.map blank)=⟨o,ss⟩ := by
    have l : Leg.slot ∘ blank = id := rfl
    simp [schedule,List.map_map,l]
  unfold answer
  rw [eq]
  split
  · rfl
  next no =>
    cases k : Parts.answer v c p t ⟨o,ss⟩ ds with
    | none => rfl
    | some z =>
      have hit : Routed (ss.map blank) (delivered p t) := by
        cases z with
        | proper b => exact noExtra ((proper_basis ..).mp k).1.2.2.2
        | acceptedLate b => exact noExtra ((other_basis ..).mp k).2.2.1.2.2.2
      exact False.elim (no ((visit_iff ..).mpr hit))

theorem conserve {v c p t o rs ds z} (h : answer v c p t o rs ds=some z) :
    balance p.terms.claim t ((delivered p t).map paper)=⟨p.terms.claim.units,0,0⟩ ∧
    ordered (rs.map Leg.slot)=supplied (delivered p t) ∧ rs.length≤(delivered p t).length := by
  obtain ⟨b,n,k⟩ := money ((answer_iff ..).mp h).2
  exact ⟨b,n,by simpa only [schedule,List.length_map] using k⟩

end Dogma.Fulfilment.Slots.Parts.Places
