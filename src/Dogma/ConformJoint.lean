import Dogma.ConformTests


set_option autoImplicit false
namespace Dogma.Standard.Conform.Joint
variable {α : Type}

def whole (v) (qs : List (Question α)) (acts : List α) :=
  acts.filter fun e => assess v qs acts e==.yes

theorem alternative (v) (qs : List (Question α)) (acts b) :
    b ∈ whole v qs acts ↔ b∈acts ∧ (∃ q, q∈qs) ∧
    ∀ q∈qs, ∃ t r, reach q=.consider (.reached t (.resolved r)) ∧
      Fits v (q.interpret t r) b := by
  simp only [whole,List.mem_filter,beq_iff_eq,complete,proper]

def strong (v) (qs : List (Question α)) (acts a) :=
  if assess v qs acts a == .no && (whole v qs acts).isEmpty
  then Evidence.unknown else assess v qs acts a

theorem rejects (v) (qs : List (Question α)) (acts a) :
    strong v qs acts a=.no ↔
    (∃ q∈qs, grade v q acts a=.no) ∧ ∃ b∈acts, ∀ q∈qs, grade v q acts b=.yes := by
  have test (s : Evidence) (u : List α) :
      (if s == .no && u.isEmpty then Evidence.unknown else s)=.no ↔
      s=.no ∧ ∃ b, b ∈ u := by
    rw [←nonempty]; cases s <;> cases u.isEmpty <;> decide
  rw [strong,test,breach]
  simp only [whole,List.mem_filter,beq_iff_eq,complete]
  apply and_congr_right
  rintro ⟨q,h,_⟩
  simp [show ∃ r, r ∈ qs from ⟨q,h⟩]

theorem positive (v) (qs : List (Question α)) (acts a) :
    strong v qs acts a=.yes ↔ assess v qs acts a=.yes := by
  unfold strong
  cases assess v qs acts a <;> cases (whole v qs acts).isEmpty <;> decide

theorem noWitness (v) (qs : List (Question α)) (acts a)
    (h : ∀ b∈acts, ¬∀ q∈qs, grade v q acts b=.yes) :
    strong v qs acts a≠.no := by
  rintro ok
  obtain ⟨_,b,m,w⟩ := (rejects ..).mp ok
  exact h b m w

end Dogma.Standard.Conform.Joint
