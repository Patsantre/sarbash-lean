import Dogma.MixedElection



set_option autoImplicit false
namespace Dogma.MixedElection
open Alternative

structure History where
  f : Whole
  v : View
  t : Moment
  xs : List Event
  notices : List Cession.Mail.Letter := []
  deriving Repr, DecidableEq

namespace History
variable (h : History)

def m := h.f.m
def old := h.f.c
def now := successor h.f
def box : Cession.Mail.Box := ⟨.writing,h.notices,[]⟩
def left := h.xs.filter fun x => x.time.earlier h.m.date
def right := h.xs.filter fun x => h.m.date.earlier x.time

def relevant (x : Event) := x.deal == h.old.deal && x.what.debt == h.old.debt

def former (x : Event) :=
  h.relevant x && h.m.date.earlier x.time &&
    match x.what.way with
    | .conduct d => d.recipient == h.old.k
    | _ => false

def crossing (x : Event) :=
  h.relevant x &&
    match x.what.way with
    | .written l => l.sent.through h.m.date && !l.arrival.any (fun d => d.earlier h.m.date)
    | _ => false

theorem disputed (n : Nat) (x : Event) :
    Transfer.disputed (file h.f n) x = (h.crossing x || h.former x) := by
  unfold Transfer.disputed crossing former relevant
  cases x.what.way <;> by_cases u : x.deal = h.f.c.deal <;>
    by_cases w : x.what.debt = h.f.c.debt <;> simp [file,m,old,u,w]



def protectedOld (x : Event) :=
  h.former x && !Cession.Mail.seen h.box x.time h.m

def Former (x : Event) :=
  x.deal = h.old.deal ∧ x.what.debt = h.old.debt ∧ h.m.date.earlier x.time = true ∧
  ∃ d, x.what.way = .conduct d ∧ d.recipient = h.old.k

def ProtectedOld (x : Event) :=
  h.Former x ∧ ∀ l ∈ h.notices, ¬ Cession.Mail.Effective .writing h.m x.time l

theorem former_iff (x) : h.former x = true ↔ h.Former x := by
  unfold former Former
  cases x.what.way <;> simp [relevant,and_assoc]

theorem protected_iff (x) : h.protectedOld x = true ↔ h.ProtectedOld x := by
  simp [protectedOld,ProtectedOld,former_iff,← Bool.not_eq_true,Cession.Mail.notified,box]



theorem fiction (x : Event) (d : Delivery) (w : x.what.way = .conduct d)
    (debt : x.what.debt = h.old.debt) (z) (size : d.units = x.what.act.units)
    (line : Cession.Mail.Fiction.onOld
      (Transfer.original (file h.f x.what.act.units) x.what.act)
      h.m (Transfer.source (file h.f x.what.act.units)).cause
      h.f.permitted h.box (delivery x d) = some z) :
    h.protectedOld x = true ↔ z.balance = 0 := by
  obtain ⟨_,_,after,q,_⟩ := (Cession.Mail.Fiction.record ..).mp line
  have g : h.Former x := ⟨q.1,debt,after,d,w,q.2.2.1.2.1.symm⟩
  rw [protected_iff,Cession.Mail.Fiction.extinguished line]
  exact ⟨fun t => ⟨Nat.le_of_eq size.symm,t.2⟩,fun t => ⟨g,t.2⟩⟩

inductive Gate where
  | invalid | orderOpen | letterInTransit | noticeOrder | ready
  deriving Repr, DecidableEq

def plausible :=
  h.old.suitable && h.now.suitable && h.old.acts.all (fun a => a.mode == .doAct) &&
  h.old.fromTime.through h.m.date && h.m.date.through h.t && full h.f &&
  Trace.ordered h.xs && h.xs.all (fun x =>
    x.uid != h.m.id && coherent x && x.time.through h.t &&
    Clock.moment h.v.count x == some x.time) &&
  Cession.Mail.sequenceOK h.box h.m h.t

def Facts :=
  Admissible h.old ∧ Admissible h.now ∧ (∀ a ∈ h.old.acts, a.mode = .doAct) ∧
  h.old.fromTime.through h.m.date = true ∧ h.m.date.through h.t = true ∧ Title h.f ∧
  Trace.Admissible h.xs ∧ (∀ x ∈ h.xs, x.uid ≠ h.m.id ∧ coherent x = true ∧
    x.time.through h.t = true ∧ Clock.moment h.v.count x = some x.time) ∧
  Cession.Mail.ConsistentDates h.box h.m h.t

theorem facts_iff : h.plausible = true ↔ h.Facts := by
  simp only [plausible,Facts,Bool.and_eq_true,suitable_iff,List.all_eq_true,beq_iff_eq,
    bne_iff_ne,Trace.ordered_iff,Cession.Mail.sequence_iff,and_assoc]
  exact and_congr_right fun a => by rw [full_iff h.f a]

def gate :=
  if !h.plausible then Gate.invalid
  else if h.xs.any (fun x => h.relevant x && x.time == h.m.date) then .orderOpen
  else if h.xs.any h.crossing then .letterInTransit
  else if h.xs.any (fun x => h.former x && Cession.Mail.undecided h.box x.time h.m)
    then .noticeOrder
  else .ready

def Ready :=
  h.Facts ∧
  (∀ x ∈ h.xs, x.deal = h.old.deal → x.what.debt = h.old.debt → x.time ≠ h.m.date) ∧
  (∀ x ∈ h.xs, h.crossing x ≠ true) ∧
  (∀ x ∈ h.xs, h.Former x → Cession.Mail.undecided h.box x.time h.m ≠ true)

theorem gate_iff : h.gate = .ready ↔ h.Ready := by
  have step (p : Prop) [Decidable p] (a b : Gate) (k : a ≠ .ready) :
      (if p then a else b) = .ready ↔ ¬p ∧ b = .ready := by split <;> simp_all
  rw [gate,step _ .invalid _ (by decide),step _ .orderOpen _ (by decide),
    step _ .letterInTransit _ (by decide),step _ .noticeOrder _ (by decide)]
  simp only [Ready,List.any_eq_true,Bool.and_eq_true,relevant,
    former_iff,beq_iff_eq,Bool.not_eq_true]
  simp [facts_iff]




def candidate (x : Event) :=
  can h.v h.now h.t x ||
    (h.protectedOld x && x.what.actor == beforeChoice h.v.reading h.now x.time &&
      can h.v h.old h.t x)

def Eligible (x : Event) :=
  Effective h.v h.now h.t x ∨
    h.ProtectedOld x ∧ x.what.actor = beforeChoice h.v.reading h.now x.time ∧
      Effective h.v h.old h.t x

theorem candidate_iff (x) : h.candidate x = true ↔ h.Eligible x := by
  simp [candidate,Eligible,can_iff,protected_iff,and_assoc]

def settles (x y : Event) :=
  satisfies h.now x h.t y || (h.protectedOld y && satisfies h.old x h.t y)

def Payment (x y : Event) :=
  Performed h.now x h.t y ∨ h.ProtectedOld y ∧ Performed h.old x h.t y

theorem settles_iff (x y) : h.settles x y = true ↔ h.Payment x y := by
  simp [settles,Payment,satisfies_iff,protected_iff]

def Prior (x : Event) := Decisive h.v h.old h.m.date h.left x
def Unfixed := ∀ y ∈ h.left, ¬ Effective h.v h.old h.m.date y
def Later (x : Event) :=
  x ∈ h.right ∧ h.Eligible x ∧ ∀ y ∈ h.right, h.Eligible y → x.time.through y.time = true
def Chosen (x : Event) := h.Prior x ∨ h.Unfixed ∧ h.Later x
def Vacant := h.Unfixed ∧ ∀ y ∈ h.right, ¬ h.Eligible y
def PaidBefore (x : Event) := ∃ y ∈ h.xs, Performed h.old x h.m.date y
def PaidAfter (x : Event) := ∃ y ∈ h.right, h.Payment x y

def pick :=
  match h.left.find? (can h.v h.old h.m.date) with
  | some x => some x
  | none => h.right.find? h.candidate

theorem unchosen : h.left.find? (can h.v h.old h.m.date) = none ↔ h.Unfixed := by
  simp only [Trace.missing,Unfixed,Ne,can_iff]

theorem vacant_iff : h.pick = none ↔ h.Vacant := by
  rw [pick,Vacant,← unchosen]
  cases h.left.find? (can h.v h.old h.m.date) <;> simp [Trace.missing,candidate_iff]

theorem picked_iff (x) (o : Trace.Admissible h.xs) : h.pick = some x ↔ h.Chosen x := by
  have l : h.left.find? (can h.v h.old h.m.date) = some x ↔ h.Prior x :=
    first_iff _ _ _ _ _ (Trace.ordered_subset o _)
  have r : h.right.find? h.candidate = some x ↔ h.Later x := by
    rw [Trace.earliest _ h.right _ (Trace.ordered_subset o _)]
    simp only [Trace.First,Later,candidate_iff]
  rw [pick,Chosen,← l,← r,← unchosen]
  cases h.left.find? (can h.v h.old h.m.date) <;> simp

theorem unique (x y) (o : Trace.Admissible h.xs)
    (a : h.Chosen x) (b : h.Chosen y) : x = y :=
  Option.some.inj (((h.picked_iff x o).mpr a).symm.trans ((h.picked_iff y o).mpr b))

theorem before_iff (x) :
    h.xs.any (satisfies h.old x h.m.date) = true ↔ h.PaidBefore x := by
  simp [PaidBefore,List.any_eq_true,satisfies_iff]

theorem after_iff (x) : h.right.any (h.settles x) = true ↔ h.PaidAfter x := by
  simp [PaidAfter,List.any_eq_true,settles_iff]

theorem noEarlier (x) (g : x ∈ h.right) : ¬h.PaidBefore x := by
  rintro ⟨y,_,a,b,_⟩
  have k : h.m.date.earlier x.time = true := (List.mem_filter.mp g).2
  simp only [Moment.through_iff,Moment.before_iff] at k a b
  omega

theorem rightOrder (g : h.Ready) : Trace.Admissible h.right :=
  Trace.ordered_subset g.1.2.2.2.2.2.2.1 _

theorem ordered (g : h.Ready) : Trace.Admissible h.xs := g.1.2.2.2.2.2.2.1

theorem well (g : h.Ready) :
    Well h.old h.m.date h.left ∧ Well h.now h.t h.right := by
  obtain ⟨a,b,_,c,d,_,o,e,_⟩ := g.1
  have k (p : Event → Bool) : (h.xs.filter p).all coherent = true :=
    (List.all_eq_true ..).mpr fun x i => (e x (List.mem_filter.mp i).1).2.1
  exact ⟨⟨a,c,Trace.ordered_subset o _,k _⟩,
    ⟨b,Moment.inclusive c d,Trace.ordered_subset o _,k _⟩⟩
theorem apart (r : h.Ready) : h.old.k ≠ h.now.k := by
  obtain ⟨_,_,_,e,n,_⟩ := r.1.2.2.2.2.2.1
  exact fun k => n (e.symm.trans k)


theorem notDirect (r : h.Ready) (y) (a : h.Former y) :
    ¬ Effective h.v h.now h.t y ∧ ∀ x, ¬ Performed h.now x h.t y := by
  obtain ⟨_,_,_,d,w,e⟩ := a
  have no (i : Act) : ¬ Qualifies (owes h.now i) (delivery y d) :=
    fun g => h.apart r (e.symm.trans g.2.2.1.2.1.symm)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,b⟩
    simp only [Expressed,w] at b
    exact no _ b.2.1
  · rintro x ⟨_,_,_,_,_,z,k,g,_⟩
    cases Way.conduct.inj (k.symm.trans w)
    exact no _ g

theorem formerPayment (r : h.Ready) (x y) (a : h.Former y) :
    h.settles x y = true ↔ Performed h.old x h.t y ∧
      ∀ l ∈ h.notices, ¬ Cession.Mail.Effective .writing h.m y.time l := by
  simp [settles_iff,Payment,(h.notDirect r y a).2 x,ProtectedOld,a,and_comm]

theorem formerChoice (r : h.Ready) (y) (a : h.Former y) :
    h.candidate y = true ↔
      (∀ l ∈ h.notices, ¬ Cession.Mail.Effective .writing h.m y.time l) ∧
      y.what.actor = beforeChoice h.v.reading h.now y.time ∧ Effective h.v h.old h.t y := by
  simp [candidate_iff,Eligible,(h.notDirect r y a).1,ProtectedOld,a]

theorem misaddressed (r : h.Ready) (x : Event) (byD : x.what.actor = h.old.d)
    (bad : (∃ b, x.what.way = .oral h.old.k b) ∨
      ∃ l, x.what.way = .written l ∧ l.toWhom = h.old.k) :
    h.candidate x = false := by
  have d : x.what.actor = h.now.d := byD
  have n := h.apart r
  rw [Bool.eq_false_iff,Ne,candidate_iff]
  rintro (⟨_,_,_,_,_,_,_,e⟩ | ⟨⟨⟨_,_,_,z,w,_⟩,_⟩,_⟩)
  · rcases bad with ⟨b,g⟩|⟨l,g,j⟩ <;> simp [Expressed,g,Target,d,n, *] at e
  · rcases bad with ⟨b,g⟩|⟨l,g,_⟩ <;> simp [g] at w

theorem deliverySelf {v : View} {a : Case} {t : Moment} {x : Event}
    (e : Effective v a t x) {d : Delivery} (w : x.what.way = .conduct d) :
    Performed a x t x := by
  obtain ⟨_,k,_,u,_,_,_,g⟩ := e
  simp only [Expressed,w] at g
  exact ⟨by simp [Moment.through],u,k,g.1,rfl,d,w,g.2⟩


theorem byDelivery (x) (c : h.Chosen x) (d) (w : x.what.way = .conduct d) :
    (h.Prior x ∧ h.PaidBefore x) ∨ (h.Later x ∧ h.PaidAfter x) := by
  rcases c with a | ⟨_,a⟩
  · exact Or.inl ⟨a,x,(List.mem_filter.mp a.1).1,deliverySelf a.2.1 w⟩
  · refine Or.inr ⟨a,x,a.1,?_⟩
    rcases a.2.1 with u | ⟨p,_,u⟩
    · exact Or.inl (deliverySelf u w)
    · exact Or.inr ⟨p,deliverySelf u w⟩



theorem persists (ys : List Event) (after : ∀ y ∈ ys, h.m.date.earlier y.time = true)
    (x) (was : h.pick = some x) :
    {h with xs := h.xs ++ ys}.pick = some x := by
  have leftNone : ys.filter (fun y => y.time.earlier h.m.date) = [] := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have late := after y (by simp)
      have no : ¬y.time.earlier h.m.date = true := by
        simp only [Moment.before_iff] at late ⊢; omega
      simp [List.filter_cons,no,ih (fun z i => after z (by simp [i]))]
  have append (p : Event → Bool) (xs : List Event) :
      (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
    induction xs with
    | nil => rfl
    | cons y xs ih => cases z : p y <;> simp [List.filter_cons,z,ih]
  have L : {h with xs := h.xs ++ ys}.left = h.left := by
    change (h.xs ++ ys).filter (fun y => y.time.earlier h.m.date) = _
    rw [append,leftNone,List.append_nil]; rfl
  have R : {h with xs := h.xs ++ ys}.right =
      h.right ++ ys.filter (fun (y : Event) => h.m.date.earlier y.time) := append ..
  rw [pick,L,R]
  change (match h.left.find? (can h.v h.old h.m.date) with
    | some y => some y
    | none => (h.right ++ ys.filter (fun (y : Event) => h.m.date.earlier y.time)).find? h.candidate) = _
  unfold pick at was
  cases e : h.left.find? (can h.v h.old h.m.date) <;> rw [e] at was
  · exact Many.persists h.candidate _ _ _ was
  · exact was

end History
end Dogma.MixedElection
