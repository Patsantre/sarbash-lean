import Dogma.CessionLatest
set_option autoImplicit false
namespace Dogma.Cession.Mail




def sequenceOK (b : Box) (m : Move) (t : Moment) :=
  b.letters.all fun l =>
    !related b.view m l || !l.reached.any (fun d => d.through t && !l.sent.through d)

def ConsistentDates (b : Box) (m : Move) (t : Moment) :=
  ∀ l ∈ b.letters, Concerns b.view m l → ∀ d, l.reached=some d → d.through t=true → l.sent.through d=true

theorem sequence_iff (b m t) : sequenceOK b m t=true ↔ ConsistentDates b m t := by
  rw [sequenceOK,List.all_eq_true]
  unfold ConsistentDates
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  cases u : related b.view m l <;> cases k : l.reached <;> simp [←related_iff,u,k,Option.any]
  next d => cases d.through t <;> simp

theorem backwards (b m t l d) (j : l ∈ b.letters) (k : Concerns b.view m l)
    (a : l.reached=some d) (e : d.through t=true) (w : l.sent.through d=false) :
    sequenceOK b m t=false := by
  rw [Bool.eq_false_iff,Ne,sequence_iff]
  intro h
  exact Bool.false_ne_true (w.symm.trans (h l j k d a e))
def datesIn (b : Box) (t : Moment) (ms : List Move) :=
  ms.all fun m => sequenceOK b m t

theorem chainDates (b t ms) : datesIn b t ms=true ↔
    ∀ m ∈ ms, ConsistentDates b m t := by
  simp [datesIn,List.all_eq_true,sequence_iff]

theorem earlierMove {b t ms m l d} (member : m ∈ ms) (j : l ∈ b.letters) (k : Concerns b.view m l)
    (a : l.reached=some d) (e : d.through t=true) (w : l.sent.through d=false) :
    datesIn b t ms=false := by
  rw [Bool.eq_false_iff,Ne,chainDates]
  intro h
  exact Bool.false_ne_true (w.symm.trans (h m member l j k d a e))
def priorDelivery (b : Box) (t : Moment) (m : Move) :=
  b.letters.any fun l => effective b.view m t l && l.reached != some t

def undecided (b : Box) (t : Moment) (m : Move) :=
  seen b t m && !priorDelivery b t m




def openOrder (b : Box) (t : Moment) (ms : List Move) :=
  (last b t ms).any (fun m => !priorDelivery b t m)

theorem oneDate (b t m) : openOrder b t [m]=undecided b t m := by
  cases h : seen b t m <;> simp [openOrder,undecided,last,h,Option.any]

theorem settled (b t ms) : openOrder b t ms=false ↔
    ∀ m,Final b t ms m → priorDelivery b t m=true := by
  simp only [openOrder,←last_iff]
  cases last b t ms <;> simp [Option.any]

def unresolved (b : Box) (t : Moment) (ms : List Move) (toHolder : Bool) :=
  !datesIn b t ms || (!toHolder && openOrder b t ms)

theorem readiness (b t ms y) : unresolved b t ms y=false ↔
    (∀ m ∈ ms, ConsistentDates b m t) ∧
    (y=true ∨ ∀ m, Final b t ms m → priorDelivery b t m=true) := by
  rw [←chainDates,←settled]
  cases y <;> simp [unresolved]



def Permitted (b k : Box) (t : Moment) :=
  ∀ m,(priorDelivery b t m=true → seen k t m=true) ∧ (seen k t m=true → seen b t m=true)

theorem allOrders (b k t ms) (p : Permitted b k t) (q : openOrder b t ms=false) :
    last k t ms=last b t ms := by
  have silent (xs : List Move) (h : Silent b t xs) : Silent k t xs := by
    intro m u
    cases z : seen k t m
    · rfl
    · have w := (p m).2 z
      rw [h m u] at w
      contradiction
  cases e : last b t ms with
  | none => exact (none_iff ..).mpr (silent _ ((none_iff ..).mp e))
  | some m =>
    have a := (last_iff ..).mp e
    have c := (p m).1 ((settled ..).mp q m a)
    obtain ⟨_,u,v,w,y⟩ := a
    exact (last_iff ..).mpr ⟨c,u,v,w,silent v y⟩

theorem fixedTarget (b k t ms first) (p : Permitted b k t)
    (q : unresolved b t ms false=false) : target k t first ms=target b t first ms := by
  have u := ((readiness ..).mp q).2.resolve_left (by decide)
  simp [target,allOrders b k t ms p ((settled ..).mpr u)]

theorem firstOnly (b t m) (h : undecided b t m=true) :
    collision b t [m]=true := by
  simp only [undecided,Bool.and_eq_true,Bool.not_eq_true,seen,List.any_eq_true] at h
  obtain ⟨⟨l,p,g⟩,u⟩ := h
  refine (tie_iff ..).2 ⟨m,by simp,l,p,(effective_iff ..).1 g,?_⟩
  apply Classical.byContradiction
  intro q
  have v : priorDelivery b t m=true := List.any_eq_true.mpr ⟨l,p,by simp [g,q]⟩
  simp [v] at u
end Dogma.Cession.Mail
