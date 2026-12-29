import Dogma.SlotPerformance




set_option autoImplicit false
namespace Dogma.Fulfilment.Slots.Parts

def amount (x : Piece) := x.event.act.what.units
def allot (s : Slot) (x : Piece) := {s with units:=amount x}
def rest (s : Slot) (ss : List Slot) (x : Piece) :=
  if amount x=s.units then ss else {s with units:=s.units-amount x}::ss

def accepts (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply) :
    List Slot → List Piece → Bool
  | [],[] => true
  | s::ss,x::xs => decide (amount x ≤ s.units) && slotOK v o t ds (allot s x) x &&
      accepts v o t ds (rest s ss x) xs
  | _,_ => false

inductive Assigned (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply) :
    List Slot → List Piece → Prop where
  | done : Assigned v o t ds [] []
  | finish {s ss x xs} : amount x=s.units → Fits v o t ds s x →
      Assigned v o t ds ss xs → Assigned v o t ds (s::ss) (x::xs)
  | part {s ss x xs} : amount x<s.units → Fits v o t ds (allot s x) x →
      Assigned v o t ds ({s with units:=s.units-amount x}::ss) xs →
      Assigned v o t ds (s::ss) (x::xs)

theorem sameSlot {s x} (h : amount x=s.units) : allot s x=s := by
  simp [allot,h]

theorem exact (v o t ds ss xs) :
    accepts v o t ds ss xs=true ↔ Assigned v o t ds ss xs := by
  constructor
  · induction xs generalizing ss with
    | nil => cases ss with
      | nil => exact fun _ => .done
      | cons => simp [accepts]
    | cons x xs ih =>
      cases ss with
      | nil => simp [accepts]
      | cons s ss =>
        simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,slot_iff]
        rintro ⟨⟨le,g⟩,a⟩
        by_cases k : amount x=s.units
        · rw [sameSlot k] at g
          rw [rest,if_pos k] at a
          exact .finish k g (ih _ a)
        · rw [rest,if_neg k] at a
          exact .part (Nat.lt_of_le_of_ne le k) g (ih _ a)
  · intro h
    induction h with
    | done => rfl
    | finish a g _ ih =>
      simp only [accepts,sameSlot a,rest,if_pos a,a,decide_eq_true_eq,slot_iff,
        Bool.and_eq_true]
      exact ⟨⟨Nat.le_refl _,g⟩,ih⟩
    | part a g _ ih =>
      simp only [accepts,rest,if_neg (Nat.ne_of_lt a),decide_eq_true_eq,slot_iff,
        Bool.and_eq_true]
      exact ⟨⟨Nat.le_of_lt a,g⟩,ih⟩

theorem previous {v o t ds ss xs} (h : Matched v o t ds ss xs) :
    Assigned v o t ds ss xs := by
  induction h with
  | done => exact .done
  | next g _ ih => exact .finish g.2.1 g ih

def ordered : List Slot → Nat
  | [] => 0
  | s::xs => s.units+ordered xs

def supplied : List Piece → Nat
  | [] => 0
  | x::xs => amount x+supplied xs

theorem total {v o t ds ss xs} (h : Assigned v o t ds ss xs) :
    ordered ss=supplied xs := by
  induction h with
  | done => rfl
  | finish e _ _ ih => simp [ordered,supplied,e,ih]
  | part a _ _ ih =>
    simp only [ordered,supplied] at ih ⊢
    omega

theorem step {v o t ds s ss x xs} (h : Assigned v o t ds (s::ss) (x::xs)) :
    0<amount x ∧ amount x≤s.units ∧ s.start.through x.event.act.time=true ∧
      (s.stop.earlier x.event.act.time=true →
        v=.accepted ∧ ∃ d ∈ visible t ds, d.what.forEvent=x.event.act.uid ∧
          d.what.byWhom=o.claim.creditor ∧ x.event.act.time.earlier d.time=true ∧
          d.time.through t=true) ∧
      Assigned v o t ds (rest s ss x) xs := by
  obtain ⟨⟨le,w⟩,tail⟩ := (show (amount x ≤ s.units ∧ Fits v o t ds (allot s x) x) ∧
    Assigned v o t ds (rest s ss x) xs by
      have a := (exact ..).mpr h
      simpa only [accepts,Bool.and_eq_true,decide_eq_true_eq,slot_iff,exact] using a)
  obtain ⟨pos,_,_,_,first,k⟩ := w
  refine ⟨pos,le,first,?_,tail⟩
  intro later
  rcases k with timely|⟨reading,_,d,j,approval⟩
  · change x.event.act.time.through s.stop=true at timely
    simp only [Moment.before_iff,Moment.through_iff] at timely later
    omega
  obtain ⟨a,b,c,e,_⟩ := approved_act approval
  exact ⟨reading,d,j,a,b,c,e⟩

end Dogma.Fulfilment.Slots.Parts
