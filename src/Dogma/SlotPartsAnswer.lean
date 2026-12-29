import Dogma.SlotParts
set_option autoImplicit false
namespace Dogma.Fulfilment.Slots.Parts



def test (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment) (f : Plan)
    (ds : List Reply) :=
  f.order == p.terms && (v == .quoted || archive p t ds) &&
    performance c (atCut v p t) t && accepts v p.terms t ds f.slots (delivered p t)

def Complete (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment) (f : Plan)
    (ds : List Reply) :=
  f.order = p.terms ∧ (v = .quoted ∨ Sound p t ds) ∧
  Proper c (atCut v p t) t ∧ Assigned v p.terms t ds f.slots (delivered p t)

theorem test_iff (v c p t f ds) : test v c p t f ds = true ↔ Complete v c p t f ds := by
  simp [test,Complete,archive_iff,proper_iff,exact,and_assoc]

def answer (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment) (f : Plan)
    (ds : List Reply) : Option Basis :=
  if test .quoted c p t f ds then some (.proper p.terms.claim)
  else if v == .accepted && test .accepted c p t f ds then some (.acceptedLate p.terms.claim)
  else none

theorem proper_basis (v c p t f ds b) : answer v c p t f ds = some (.proper b) ↔
    Complete .quoted c p t f ds ∧ p.terms.claim = b := by
  unfold answer
  split
  · next h => simp [(test_iff ..).mp h]
  · next h => split <;> simp [←test_iff,h]

theorem other_basis (v c p t f ds b) : answer v c p t f ds = some (.acceptedLate b) ↔
    ¬Complete .quoted c p t f ds ∧ v = .accepted ∧
    Complete .accepted c p t f ds ∧ p.terms.claim = b := by
  simp only [answer,←test_iff]
  split
  · next h => simp [h]
  · next h =>
    simp only [h,not_false_eq_true,true_and]
    split
    · next m =>
      obtain ⟨k,y⟩ := Bool.and_eq_true .. |>.mp m
      simp [(beq_iff_eq ..).mp k,y]
    · next m =>
      simp only [Bool.and_eq_true,beq_iff_eq] at m
      simp [← and_assoc,m]

theorem former {v c p t f ds b} (h : answer v c p t f ds = some (.proper b)) :
    resolve c t (.doAct p) = some (.full b) := by
  obtain ⟨⟨_,_,k,_⟩,rfl⟩ := (proper_basis ..).mp h
  exact (rightReason ..).mpr ⟨k,rfl⟩


theorem cardinal {v o t ds ss xs} (h : Assigned v o t ds ss xs) :
    ss.length ≤ xs.length ∧ (ss.length=xs.length → Matched v o t ds ss xs) := by
  induction h with
  | done => exact ⟨Nat.le_refl _,fun _ => .done⟩
  | finish _ a _ ih =>
    exact ⟨Nat.succ_le_succ ih.1,fun eq => .next a (ih.2 (Nat.succ.inj eq))⟩
  | part _ _ _ ih =>
    simp only [List.length_cons] at ih ⊢
    exact ⟨by omega,fun eq => False.elim (by omega)⟩

theorem compatible (v c p t) (f : Plan) (ds) (eq : f.slots.length=(delivered p t).length) :
    test v c p t f ds=Slots.test v c p t f ds := by
  rw [Bool.eq_iff_iff,test_iff,Slots.test_iff]
  exact ⟨fun ⟨j,k,g,a⟩ => ⟨j,k,g,(cardinal a).2 eq⟩,
         fun ⟨j,k,g,a⟩ => ⟨j,k,g,previous a⟩⟩

theorem extend {v c p t f ds z} (h : Slots.answer v c p t f ds=some z) :
    answer v c p t f ds=some z := by
  have e : f.slots.length=(delivered p t).length := by
    simpa only [List.length_map] using congrArg List.length (Slots.conserve h).2
  rw [answer,compatible _ _ _ _ _ _ e,compatible _ _ _ _ _ _ e]
  exact h

theorem money {v c p t f ds z} (h : answer v c p t f ds=some z) :
    balance p.terms.claim t ((delivered p t).map paper)=⟨p.terms.claim.units,0,0⟩ ∧
    ordered f.slots=supplied (delivered p t) ∧ f.slots.length≤(delivered p t).length := by
  have k : ∃ w, Complete w c p t f ds := by
    cases z with
    | proper _ => exact ⟨_,((proper_basis ..).mp h).1⟩
    | acceptedLate _ => exact ⟨_,((other_basis ..).mp h).2.2.1⟩
  obtain ⟨w,_,_,a,m⟩ := k
  have u := (covered ((proper_iff ..).mpr a)).1
  rw [(same_entries ..).1,(same_entries ..).2] at u
  exact ⟨u,total m,(cardinal m).1⟩

theorem novel {v c p t f ds z} (h : answer v c p t f ds=some z)
    (no : Slots.answer v c p t f ds=none) : f.slots.length<(delivered p t).length := by
  apply Nat.lt_of_le_of_ne (money h).2.2
  intro e
  rw [answer,compatible _ _ _ _ _ _ e,compatible _ _ _ _ _ _ e] at h
  rw [Slots.answer] at no
  rw [no] at h
  contradiction

end Dogma.Fulfilment.Slots.Parts
