import Dogma.SlotCalendar




set_option autoImplicit false
namespace Dogma.Fulfilment.Slots

structure Plan where
  order : Quality.Order
  slots : List Slot

def atCut (v : Reading) (p : Positive) (t : Moment) :=
  match v with
  | .quoted => p
  | .accepted => {p with terms:={p.terms with due:=t}}

theorem same_entries (v p t) :
    delivered (atCut v p t) t = delivered p t ∧
    (atCut v p t).terms.claim = p.terms.claim := by
  cases v <;> exact ⟨rfl,rfl⟩




def test (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment) (f : Plan)
    (ds : List Reply) :=
  f.order == p.terms && (v == .quoted || archive p t ds) &&
    performance c (atCut v p t) t && covers v p.terms t ds f.slots (delivered p t)

def Complete (v : Reading) (c : Standard.Reading) (p : Positive) (t : Moment) (f : Plan)
    (ds : List Reply) :=
  f.order = p.terms ∧ (v = .quoted ∨ Sound p t ds) ∧
  Proper c (atCut v p t) t ∧ Matched v p.terms t ds f.slots (delivered p t)

theorem test_iff (v c p t f ds) : test v c p t f ds = true ↔ Complete v c p t f ds := by
  simp [test,Complete,archive_iff,proper_iff,covers_iff,and_assoc]

inductive Basis where
  | proper (b : Bond)
  | acceptedLate (b : Bond)
  deriving Repr, DecidableEq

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

theorem conserve {v c p t f ds z} (h : answer v c p t f ds = some z) :
    balance p.terms.claim t ((delivered p t).map paper) = ⟨p.terms.claim.units,0,0⟩ ∧
    f.slots.map Slot.units = (delivered p t).map (fun x => x.event.act.what.units) := by
  have k : ∃ w, Complete w c p t f ds := by
    cases z with
    | proper _ => exact ⟨_,((proper_basis ..).mp h).1⟩
    | acceptedLate _ => exact ⟨_,((other_basis ..).mp h).2.2.1⟩
  obtain ⟨w,_,_,a,m⟩ := k
  have u := (covered ((proper_iff ..).mpr a)).1
  rw [(same_entries ..).1,(same_entries ..).2] at u
  exact ⟨u,(correspondence m).1⟩

theorem quote_unaffected (v c p t f ds rs b) :
    answer v c p t f ds = some (.proper b) ↔ answer v c p t f rs = some (.proper b) := by
  have same (ss xs) : covers .quoted p.terms t ds ss xs = covers .quoted p.terms t rs ss xs := by
    induction ss generalizing xs with
    | nil => cases xs <;> rfl
    | cons s ss ih =>
      cases xs with
      | nil => rfl
      | cons x xs => simp [covers,slotOK,ih,show (Reading.quoted == Reading.accepted) = false from rfl]
  simp only [proper_basis,←test_iff,test,same,Bool.true_or,beq_self_eq_true]

end Dogma.Fulfilment.Slots
