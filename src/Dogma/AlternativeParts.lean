import Dogma.ElectionClock
import Dogma.Instalments





set_option autoImplicit false
namespace Dogma.Alternative.Parts

inductive Trigger where
  | first | completion
  deriving Repr, DecidableEq

inductive Admission where

  | due

  | taken
  deriving Repr, DecidableEq

structure Rules where
  a : Case
  policy : Act → Instalments.Policy


  accepted : Key → Bool
  trigger : Trigger
  admission : Admission
  view : View := {}

structure Window where
  stop : Moment
  allows : Moment → Bool

abbrev Receipts := List (Item Delivery)

def rest (a : Case) (i : Act) (n : Nat) : Bond :=
  {owes a i with units := i.units - n}

variable (r : Rules) (i : Act) (w : Window)

def admitPart (n : Nat) (p : Item Delivery) : Bool :=
  match r.admission with
  | .due => Instalments.mustTake (r.policy i) (rest r.a i n) p
  | .taken => Instalments.admissible ((r.policy i).forDebt (owes r.a i)) p

def Admitted (n : Nat) (p : Item Delivery) : Prop :=
  (r.admission = .due ∧ Instalments.Due (r.policy i) (rest r.a i n) p) ∨
  (r.admission = .taken ∧
    ((Qualifies (owes r.a i) p ∧ p.what.units = i.units) ∨
      Instalments.Divisible ((r.policy i).forDebt (owes r.a i)) p))

theorem admitPart_iff (n p) : admitPart r i n p = true ↔ Admitted r i n p := by
  cases h : r.admission <;>
    simp [admitPart,Admitted,h,Instalments.must_iff,Instalments.admissible_iff] <;> rfl

theorem admitted_bounds (n p) (h : Admitted r i n p) :
    Qualifies (owes r.a i) p ∧ p.what.units ≤ i.units ∧
    (r.admission = .due → n + p.what.units ≤ i.units) := by
  rcases h with ⟨_,h⟩ | ⟨g,h⟩
  · have k : Qualifies (rest r.a i n) p ∧ p.what.units ≤ i.units - n := by
      rcases h with ⟨q,e⟩ | ⟨⟨q,l,_⟩,_⟩
      · exact ⟨q,Nat.le_of_eq e⟩
      · exact ⟨q,Nat.le_of_lt l⟩
    have pos := k.1.2.2.2
    refine ⟨?_,by omega,by intro; omega⟩
    rw [← direct_iff]
    exact (direct_iff (rest r.a i n) p).mpr k.1
  · rcases h with ⟨q,e⟩ | ⟨q,l,_⟩
    · exact ⟨q,Nat.le_of_eq e,by simp [g]⟩
    · exact ⟨q,Nat.le_of_lt l,by simp [g]⟩


def post (n : Nat) (x : Event) : Option (Item Delivery) :=
  match x.what.way with
  | .conduct d =>
    if x.time.inside r.a.fromTime w.stop && w.allows x.time &&
       x.what.debt == r.a.debt && x.what.actor == r.a.d && x.what.act == i &&
       r.accepted x.uid && admitPart r i n (delivery x d)
    then some (delivery x d) else none
  | _ => none

def Posting (n : Nat) (x : Event) (p : Item Delivery) : Prop :=
  r.a.fromTime.through x.time = true ∧ x.time.through w.stop = true ∧ w.allows x.time = true ∧
  x.what.debt = r.a.debt ∧ x.what.actor = r.a.d ∧ x.what.act = i ∧ r.accepted x.uid = true ∧
  Admitted r i n p ∧ ∃ d, x.what.way = .conduct d ∧ delivery x d = p

theorem post_iff (n x p) : post r i w n x = some p ↔ Posting r i w n x p := by
  unfold post Posting
  cases x.what.way <;> simp [Moment.inside,admitPart_iff,and_assoc]
  rintro _ _ _ _ _ _ _ rfl
  rfl



def book (n : Nat) : List Event → Receipts
  | [] => []
  | x::xs => match post r i w n x with
    | none => book n xs
    | some p => p :: book (n + p.what.units) xs


inductive Register : Nat → List Event → Receipts → Prop
  | nil (n) : Register n [] []
  | enter {n x xs p ps} (yes : Posting r i w n x p)
      (tail : Register (n + p.what.units) xs ps) : Register n (x::xs) (p::ps)
  | skip {n x xs ps} (no : ¬∃ p, Posting r i w n x p)
      (tail : Register n xs ps) : Register n (x::xs) ps

theorem book_iff (n xs ps) : book r i w n xs = ps ↔ Register r i w n xs ps := by
  constructor
  · rintro rfl
    induction xs generalizing n with
    | nil => exact .nil _
    | cons x xs ih =>
      cases h : post r i w n x with
      | none =>
        simp only [book,h]
        exact .skip (by simp [← post_iff,h]) (ih n)
      | some p =>
        simp only [book,h]
        exact .enter ((post_iff ..).mp h) (ih _)
  · intro h
    induction h with
    | nil => rfl
    | enter yes _ ih => simp only [book,(post_iff ..).mpr yes,ih]
    | skip no _ ih =>
      simp only [← post_iff] at no
      rw [book]
      split
      · exact ih
      · next h => exact (no ⟨_,h⟩).elim

theorem registered (n xs) : Register r i w n xs (book r i w n xs) :=
  (book_iff ..).mp rfl

theorem origin {n xs ps} (h : Register r i w n xs ps) {p} (m : p ∈ ps) :
    ∃ x ∈ xs, ∃ k, Posting r i w k x p := by
  induction h with
  | nil => cases m
  | enter yes _ ih =>
    rcases List.mem_cons.mp m with rfl | j
    · exact ⟨_,List.mem_cons_self ..,_,yes⟩
    · obtain ⟨y,l,k,e⟩ := ih j
      exact ⟨y,List.mem_cons_of_mem _ l,k,e⟩
  | skip _ _ ih =>
    obtain ⟨y,l,k,e⟩ := ih m
    exact ⟨y,List.mem_cons_of_mem _ l,k,e⟩

theorem posted_facts {n x p} (h : Posting r i w n x p) :
    p.uid = x.uid ∧ p.time = x.time ∧ p.time.through w.stop = true ∧
    Qualifies (owes r.a i) p ∧ (r.admission = .due → n + p.what.units ≤ i.units) := by
  obtain ⟨_,t,_,_,_,_,_,g,_,_,rfl⟩ := h
  have b := admitted_bounds r i _ _ g
  exact ⟨rfl,rfl,t,b.1,b.2.2⟩

theorem ordered {n xs ps} (h : Register r i w n xs ps) (ord : Trace.Admissible xs) :
    Trace.Admissible ps := by
  induction h with
  | nil => exact .nil
  | skip _ _ ih => cases ord with | cons _ _ tail _ => exact ih tail
  | enter yes rows ih =>
    cases ord with
    | cons _ _ tail lt =>
      refine .cons _ _ (ih tail) ?_
      intro p m
      obtain ⟨y,j,k,g⟩ := origin r i w rows m
      have a := posted_facts r i w yes
      have b := posted_facts r i w g
      rw [a.1,a.2.1,b.1,b.2.1]
      exact lt y j

theorem unique {α : Type} {xs : List (Item α)} (h : Trace.Admissible xs) :
    EventKeys.Unique (xs.map Item.uid) := by
  induction h with
  | nil => exact .nil
  | cons x xs _ sep ih =>
    refine .add ?_ ih
    intro m
    obtain ⟨y,j,e⟩ := List.mem_map.mp m
    exact (sep y j).1 e.symm

def amount : Receipts → Nat
  | [] => 0
  | p::ps => p.what.units + amount ps

theorem exactVolume {n xs ps} (h : Register r i w n xs ps) :
    volume (owes r.a i) w.stop ps = amount ps ∧
    (r.admission = .due → n ≤ i.units → n + amount ps ≤ i.units) := by
  induction h with
  | nil => simp [amount,volume]
  | skip _ _ ih => exact ih
  | enter yes _ ih =>
    obtain ⟨_,_,t,q,g⟩ := posted_facts r i w yes
    rw [volume,if_pos ⟨t,(direct_iff ..).mpr q⟩,amount,ih.1]
    exact ⟨rfl,fun v _ => (Nat.add_assoc ..) ▸ ih.2 v (g v)⟩



theorem included {n xs ps} (h : Register r i w n xs ps) {x p}
    (m : x ∈ xs) (yes : ∀ k, Posting r i w k x p) : p ∈ ps := by
  induction h with
  | nil => cases m
  | @enter n y ys q qs step _ ih =>
    rcases List.mem_cons.mp m with rfl | j
    · have eq := Option.some.inj (((post_iff ..).mpr (yes n)).symm.trans ((post_iff ..).mpr step))
      exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (ih j)
  | @skip n y ys qs no _ ih =>
    rcases List.mem_cons.mp m with rfl | j
    · exact (no ⟨p,yes n⟩).elim
    · exact ih j

theorem amount_append (ps qs : Receipts) : amount (ps ++ qs) = amount ps + amount qs := by
  induction ps with
  | nil => simp [amount]
  | cons p ps ih => simp [amount,ih,Nat.add_assoc]

theorem member_bound {p : Item Delivery} {ps : Receipts} (h : p ∈ ps) :
    p.what.units ≤ amount ps := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    rw [amount]
    rcases List.mem_cons.mp h with rfl | j
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih j) (Nat.le_add_left ..)

theorem afterStop (n xs) (late : ∀ x ∈ xs, w.stop.earlier x.time = true) :
    book r i w n xs = [] := by
  have h : ∀ p ∈ book r i w n xs, False := by
    intro p m
    obtain ⟨x,j,_,y⟩ := origin r i w (registered ..) m
    have a := late x j
    have b := y.2.1
    simp only [Moment.before_iff,Moment.through_iff] at a b
    omega
  cases g : book r i w n xs with
  | nil => rfl
  | cons p ps => exact (h p (by rw [g]; simp)).elim

theorem appendLater (n xs ys) (late : ∀ x ∈ ys, w.stop.earlier x.time = true) :
    book r i w n (xs ++ ys) = book r i w n xs := by
  induction xs generalizing n with
  | nil => exact afterStop r i w n ys late
  | cons x xs ih =>
    change book r i w n (x :: (xs ++ ys)) = _
    cases h : post r i w n x <;> simp only [book,h,ih]



theorem extend (u : Window) (n xs) (ord : Trace.Admissible xs)
    (later : w.stop.through u.stop = true)
    (same : ∀ m, m.through w.stop = true → w.allows m = u.allows m) :
    ∃ qs, book r i u n xs = book r i w n xs ++ qs := by
  induction ord generalizing n with
  | nil => exact ⟨[],rfl⟩
  | cons x xs _tail sep ih =>
    by_cases e : x.time.through w.stop = true
    · have eq : post r i w n x = post r i u n x := by
        simp [post,Moment.inside,e,Moment.inclusive e later,same _ e]
      rw [book,book,eq]
      cases post r i u n x with
      | none => exact ih n
      | some p =>
        obtain ⟨qs,h⟩ := ih (n + p.what.units)
        exact ⟨qs,by simp only [h,List.cons_append]⟩
    · have a : w.stop.earlier x.time = true := by
        simp only [Moment.before_iff,Moment.through_iff] at e ⊢
        omega
      have b : ∀ y ∈ x::xs, w.stop.earlier y.time = true := by
        intro y m
        rcases List.mem_cons.mp m with rfl | j
        · exact a
        · exact Moment.trans a ((Moment.before_iff ..).mpr (sep y j).2)
      rw [afterStop r i w _ _ b]
      exact ⟨_,rfl⟩



def prior (m : Moment) (ps : Receipts) :=
  volume (owes r.a i) m (ps.filter fun p => p.time.earlier m)

private theorem prior_zero (m ps) (h : ∀ p ∈ ps, p.time.earlier m ≠ true) :
    prior r i m ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have no := h p (List.mem_cons_self ..)
    simp only [prior,List.filter,Bool.eq_false_iff.mpr no]
    exact ih (fun q j => h q (List.mem_cons_of_mem _ j))

private theorem tail_later {x : Event} {xs n ps}
    (h : Register r i w n xs ps) (sep : ∀ y ∈ xs, x.time.earlier y.time = true) :
    ∀ p ∈ ps, p.time.earlier x.time ≠ true := by
  intro p m bad
  obtain ⟨y,j,k,g⟩ := origin _ _ _ h m
  rw [(posted_facts _ _ _ g).2.1] at bad
  have l := sep y j
  simp only [Moment.before_iff] at bad l
  omega



theorem member_iff {n xs ps} (h : Register r i w n xs ps) (ord : Trace.Admissible xs) (p) :
    p ∈ ps ↔ ∃ x ∈ xs, Posting r i w (n + prior r i x.time ps) x p := by
  induction h with
  | nil => simp
  | @skip n x xs ps no rows ih =>
    cases ord with
    | cons _ _ tail sep =>
      have late := tail_later r i w (x := x) rows (fun y j => (Moment.before_iff ..).mpr (sep y j).2)
      have miss : ¬ Posting r i w n x p := fun g => no ⟨p,g⟩
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,prior_zero r i _ ps late,
        Nat.add_zero,miss,false_or,ih tail]
  | @enter n x xs q ps yes rows ih =>
    cases ord with
    | cons _ _ tail sep =>
      obtain ⟨_,time,_,qual,_⟩ := posted_facts _ _ _ yes
      have lt : ∀ y ∈ xs, x.time.earlier y.time = true :=
        fun y j => (Moment.before_iff ..).mpr (sep y j).2
      have none : ∀ a ∈ q::ps, a.time.earlier x.time ≠ true := by
        intro a m
        rcases List.mem_cons.mp m with rfl|j
        · simp [time,Moment.earlier]
        · exact tail_later r i w (x := x) rows lt a j
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,
        prior_zero r i _ _ none,Nat.add_zero,ih tail]
      apply or_congr
      · rw [← post_iff,(post_iff ..).mpr yes,Option.some.injEq]
        exact eq_comm
      · apply exists_congr
        intro y
        apply and_congr_right
        intro j
        have e : q.time.earlier y.time = true := time.symm ▸ lt y j
        have seen : q.time.through y.time = true := by simp [Moment.through,e]
        have step : prior r i y.time (q::ps) = q.what.units + prior r i y.time ps := by
          simp [prior,List.filter,e,volume,seen,(direct_iff ..).mpr qual]
        rw [step,Nat.add_assoc]

end Dogma.Alternative.Parts
