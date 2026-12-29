import Dogma.CompleteEffect
import Dogma.PartSchedule





set_option autoImplicit false
namespace Dogma.Fulfilment.Slots

structure Slot where
  units : Nat
  start : Moment
  stop : Moment
  deriving Repr, DecidableEq

abbrev Reply := Item Accepted.Decision

def visible (t : Moment) (ds : List Reply) := ds.filter fun d => d.time.through t

def archive (p : Positive) (t : Moment) (ds : List Reply) :=
  let rs := visible t ds
  Trace.ordered rs && Many.distinct (rs.map (fun d => d.what.forEvent)) &&
    rs.all fun d => (entries p t).all fun x => d.uid != x.event.act.uid

def Sound (p : Positive) (t : Moment) (ds : List Reply) :=
  Trace.Admissible (visible t ds) ∧ Many.Distinct ((visible t ds).map (fun d => d.what.forEvent)) ∧
    ∀ d ∈ visible t ds, ∀ x ∈ entries p t, d.uid ≠ x.event.act.uid

theorem archive_iff (p t ds) : archive p t ds = true ↔ Sound p t ds := by
  simp [archive,Sound,Trace.ordered_iff,Many.distinct_iff,List.all_eq_true,and_assoc]

def record (o : Quality.Order) (s : Slot) (x : Piece) (d : Reply) : Accepted.File :=
  ⟨{unitOrder o x with due:=s.stop},x.event,false,d,[],false⟩

def approved (o : Quality.Order) (t : Moment) (s : Slot) (x : Piece) (d : Reply) :=
  Accepted.entered (record o s x d) t && d.what.finalReceipt == .yes

def Approval (o : Quality.Order) (t : Moment) (s : Slot) (x : Piece) (d : Reply) :=
  Accepted.Frame (record o s x d) t ∧ d.what.finalReceipt = .yes

theorem approved_iff (o t s x d) : approved o t s x d = true ↔ Approval o t s x d := by
  simp [approved,Approval,Accepted.entered_iff]

theorem approved_act {o t s x d} (a : Approval o t s x d) :
    d.what.forEvent = x.event.act.uid ∧ d.what.byWhom = o.claim.creditor ∧
    x.event.act.time.earlier d.time = true ∧ d.time.through t = true ∧
    Accepted.classify .acceptance (record o s x d) true = .ended := by
  obtain ⟨⟨_,_,_,_,_,c,u,_,i,j,_⟩,_⟩ := a
  exact ⟨u,c,i,j,(Accepted.end_iff ..).mpr ⟨rfl,rfl,.inr (.inl rfl)⟩⟩



inductive Reading where | quoted | accepted
  deriving Repr, DecidableEq

def slotOK (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply)
    (s : Slot) (x : Piece) :=
  let u := x.event.act.time
  0 < s.units && x.event.act.what.units == s.units && s.start.through s.stop &&
    s.stop.through o.due && s.start.through u &&
    (u.through s.stop || (v == .accepted && s.stop.earlier u &&
      (visible t ds).any (approved o t s x)))

def Fits (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply)
    (s : Slot) (x : Piece) :=
  0 < s.units ∧ x.event.act.what.units = s.units ∧ s.start.through s.stop = true ∧
  s.stop.through o.due = true ∧ s.start.through x.event.act.time = true ∧
  (x.event.act.time.through s.stop = true ∨
    v = .accepted ∧ s.stop.earlier x.event.act.time = true ∧
    ∃ d ∈ visible t ds, Approval o t s x d)

theorem slot_iff (v o t ds s x) : slotOK v o t ds s x = true ↔ Fits v o t ds s x := by
  simp [slotOK,Fits,approved_iff,List.any_eq_true,and_assoc]

def covers (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply) :
    List Slot → List Piece → Bool
  | [], [] => true
  | s::ss, x::xs => slotOK v o t ds s x && covers v o t ds ss xs
  | _, _ => false

inductive Matched (v : Reading) (o : Quality.Order) (t : Moment) (ds : List Reply) :
    List Slot → List Piece → Prop where
  | done : Matched v o t ds [] []
  | next {s ss x xs} : Fits v o t ds s x → Matched v o t ds ss xs →
      Matched v o t ds (s::ss) (x::xs)

theorem covers_iff (v o t ds ss xs) :
    covers v o t ds ss xs = true ↔ Matched v o t ds ss xs := by
  constructor
  · induction ss generalizing xs with
    | nil => cases xs with
      | nil => exact fun _ => .done
      | cons _ _ => simp [covers]
    | cons s ss ih =>
      cases xs with
      | nil => simp [covers]
      | cons x xs =>
        rw [covers,Bool.and_eq_true,slot_iff]
        exact fun ⟨a,h⟩ => .next a (ih _ h)
  · intro m
    induction m with
    | done => rfl
    | next a _ ih => simp [covers,slot_iff,a,ih]

theorem due {o t ds s ss x xs} (m : Matched .quoted o t ds (s::ss) (x::xs)) :
    x.event.act.time.through s.stop = true := by
  cases m with
  | next h _ =>
    rcases h.2.2.2.2.2 with k | ⟨k,_⟩
    · exact k
    · contradiction

theorem late {v o t ds s ss x xs} (m : Matched v o t ds (s::ss) (x::xs))
    (q : x.event.act.time.through s.stop = false) :
    v = .accepted ∧ ∃ d ∈ visible t ds, Approval o t s x d := by
  cases m with
  | next h _ =>
    rcases h.2.2.2.2.2 with k | ⟨k,_,a⟩
    · simp [q] at k
    · exact ⟨k,a⟩

theorem correspondence {v o t ds ss xs} (m : Matched v o t ds ss xs) :
    ss.map Slot.units = xs.map (fun x => x.event.act.what.units) ∧
    ∀ p ∈ ss.zip xs, Fits v o t ds p.1 p.2 := by
  induction m with
  | done => simp
  | next h _ ih =>
    refine ⟨by simp [h.2.1,ih.1],?_⟩
    intro y hy
    simp only [List.zip,List.zipWith,List.mem_cons] at hy
    rcases hy with rfl | k
    · exact h
    · exact ih.2 _ k

end Dogma.Fulfilment.Slots
