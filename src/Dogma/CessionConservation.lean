import Dogma.CessionLedger
set_option autoImplicit false
namespace Dogma.Cession.Mail
def assigned (s : State) := s.current.b.units+s.toHolder+s.toOthers
def paid (s : State) := s.toHolder+s.toOthers+s.ineffective
def handed (x : Action) : Nat := match x with | .pay d => d.units | .pass .. => 0

theorem consume_same (b : Box) (s : State) (x : Item Delivery) :
    assigned (consume b s x) = assigned s ∧ paid (consume b s x) = paid s+x.what.units := by
  have h : discharge b s x ≤ s.current.b.units ∧ discharge b s x ≤ x.what.units := by
    unfold discharge;split <;> omega
  cases w : x.what.recipient == s.current.b.creditor <;>
    simp only [consume,assigned,paid,w] <;> simp <;> omega

theorem transfer_same (s u : State) (m : Move) (c : Basis) (ok : Bool)
    (eq : transfer s m c ok = some u) :
    assigned u = assigned s ∧ paid u = paid s := by
  obtain ⟨a,h,k,rfl⟩ := (step_iff ..).mp eq
  have e := (immutable _ _ _ _ _ ((change_iff ..).mpr h)).1
  rw [k,Nat.add_zero] at e
  exact ⟨by simp [assigned,e],rfl⟩

theorem conservation (b : Box) (s u : State) (x : Item Action) (h : next b s x = some u) :
    assigned u = assigned s ∧ paid u = paid s+handed x.what := by
  unfold next at h
  split at h
  · contradiction
  · cases z : x.what with
    | pass m c ok =>
      simp only [z] at h
      split at h
      · exact transfer_same _ _ _ _ _ h
      · contradiction
    | pay d =>
      simp only [z] at h
      split at h
      · contradiction
      · cases h;exact consume_same b s ⟨x.uid,x.deal,x.time,d⟩

def cash : List (Item Action) → Nat
 | [] => 0
 | e::es => handed e.what + cash es

theorem balance (b : Box) (s z : State) (xs : List (Item Action)) (h : History b s xs z) :
    assigned z = assigned s ∧ paid z = paid s+cash xs := by
  induction h with
  | empty => exact ⟨rfl,rfl⟩
  | add s u z x xs ok _ ih =>
    obtain ⟨q,r⟩ := conservation _ _ _ _ ok
    exact ⟨ih.1.trans q,by rw [ih.2,r,cash,Nat.add_assoc]⟩

theorem no_duplicate (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) (z : State)
    (ok : review r b t xs = some z) :
    z.current.b.units+z.toHolder+z.toOthers = r.b.units ∧
    z.toHolder+z.toOthers+z.ineffective = cash (xs.filter fun x => x.time.through t) ∧
    z.toHolder+z.toOthers ≤ r.b.units := by
  have h := balance _ _ _ _ ((checked ..).mp ok).2
  simp only [beginAt,paid,assigned,Nat.add_zero,Nat.zero_add] at h
  exact ⟨h.1,h.2,by omega⟩
end Dogma.Cession.Mail
