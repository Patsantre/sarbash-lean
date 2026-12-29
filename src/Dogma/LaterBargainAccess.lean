import Dogma.LaterBargain




set_option autoImplicit false
namespace Dogma.Redress.Cap.LaterBargain

inductive Side where | creditor | debtor deriving Repr, DecidableEq
inductive Route where
  | omit
  | decline
  | replace (partner : Person)
  deriving Repr, DecidableEq





structure Move where
  bond : Bond
  actor : Person
  route : Route
  opens : Moment
  expires : Moment
  cost : Nat
  gross : Int
  deriving Repr, DecidableEq

structure Market where
  menu : List Move
  cash : Side → Nat
  rebate : Nat

def principal (x : Trial) (s : Side) :=
  let d := x.file.entry.incident.debt
  match s with
  | .creditor => d.creditor
  | .debtor => d.debtor





def openRoute (x : Trial) (s : Side) : Route → Bool
  | .omit => !(s == .creditor && x.file.terms.adhesion)
  | .decline => true
  | .replace p =>
    p != x.file.entry.incident.debt.debtor && p != x.file.entry.incident.debt.creditor

def options (x : Trial) (m : Market) (s : Side) (t : Moment) :=
  m.menu.filter fun a =>
    a.bond == x.file.entry.incident.debt && a.actor == principal x s &&
    t.inside a.opens a.expires && decide (a.cost ≤ m.cash s) && openRoute x s a.route

def Accessible (x : Trial) (m : Market) (s : Side) (t : Moment) (a : Move) :=
  a ∈ m.menu ∧ a.bond = x.file.entry.incident.debt ∧ a.actor = principal x s ∧
  a.opens.through t = true ∧ t.through a.expires = true ∧ a.cost ≤ m.cash s ∧
  match a.route with
  | .omit => s = .creditor → x.file.terms.adhesion = false
  | .decline => True
  | .replace p => p ≠ a.bond.debtor ∧ p ≠ a.bond.creditor

theorem options_iff (x m s t a) :
    a ∈ options x m s t ↔ Accessible x m s t a := by
  simp only [options,List.mem_filter,Accessible,Moment.inside,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc]
  by_cases h : a.bond = x.file.entry.incident.debt
  · cases a.route <;> cases s <;> simp [h,openRoute]
  · simp [h]

def can (x m s t) (r : Route) := (options x m s t).any fun a => a.route == r

theorem can_iff (x m s t r) :
    can x m s t r = true ↔ ∃ a, Accessible x m s t a ∧ a.route = r := by
  simp only [can,List.any_eq_true,options_iff,beq_iff_eq]

theorem package (x m t) (fixed : x.file.terms.adhesion = true) :
    can x m .creditor t .omit = false ∧
    (can x m .creditor t .decline = true ↔
      ∃ a, Accessible x m .creditor t a ∧ a.route = .decline) := by
  refine ⟨?_,can_iff ..⟩
  rw [← Bool.not_eq_true,can_iff]
  rintro ⟨a,⟨_,_,_,_,_,_,h⟩,e⟩
  rw [e] at h
  exact Bool.noConfusion (fixed.symm.trans (h rfl))





def keepOriginal (x : Trial) (m : Market) (t : Moment) :=
  can x m .creditor t .omit ||
    (x.event.earlier t && can x m .creditor t .decline)

theorem keep_iff (x m t) :
    keepOriginal x m t = true ↔
      (∃ a, Accessible x m .creditor t a ∧ a.route = .omit) ∨
      (x.event.earlier t = true ∧
        ∃ a, Accessible x m .creditor t a ∧ a.route = .decline) := by
  rw [keepOriginal,Bool.or_eq_true,Bool.and_eq_true,can_iff,can_iff]

theorem separate_proposal (x m) (fixed : x.file.terms.adhesion = true)
    (before : x.first.earlier x.event = true) (after : x.event.earlier x.later = true) :
    keepOriginal x m x.first = false ∧
    keepOriginal x m x.later = can x m .creditor x.later .decline := by
  have no : x.event.earlier x.first = false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.before_iff] at before
    omega
  simp [keepOriginal,(package x m x.first fixed).1,(package x m x.later fixed).1,no,after]




def accept (x : Trial) (m : Market) (s : Side) (w : State) : Int :=
  match s with
  | .creditor => (m.rebate : Int) - stake x w
  | .debtor => (stake x w : Int) - m.rebate

def outlook (x i m t) :=
  Evidence.conclude (possible x i t) fun w => decide (accept x m .creditor w < 0)

theorem outlook_iff (x i m t b) :
    (outlook x i m t).allows b = true ↔
      ∃ w, Compatible x i t w ∧ (b = true ↔ m.rebate < stake x w) := by
  rw [outlook,Evidence.conclude_iff]
  apply exists_congr
  intro w
  rw [possible_iff]
  apply and_congr_right
  intro _
  cases b <;> simp [accept] <;> omega




theorem overlooked_iff (x i m t a) :
    (a ∈ options x m .creditor t ∧ a.gross - (a.cost : Int) ≤ m.rebate ∧
      (possible x i t).any (fun w => decide (accept x m .creditor w < a.gross - (a.cost : Int))) = true)
    ↔ Accessible x m .creditor t a ∧
      ∃ w, Compatible x i t w ∧
        0 ≤ (m.rebate : Int) + a.cost - a.gross ∧
        (m.rebate : Int) + a.cost - a.gross < stake x w := by
  simp only [options_iff,List.any_eq_true,possible_iff,decide_eq_true_eq,accept]
  constructor
  · rintro ⟨a1,p,w,h,q⟩
    exact ⟨a1,w,h,by omega,by omega⟩
  · rintro ⟨a1,w,h,p,q⟩
    exact ⟨a1,by omega,w,h,by omega⟩



def stand (x i m s t) (k : Int) :=
  (options x m s t).any fun a =>
    (possible x i t).all fun w => decide (accept x m s w + k ≤ a.gross - a.cost)

def CanStand (x i m s t) (k : Int) :=
  ∃ a, Accessible x m s t a ∧
    ∀ w, Compatible x i t w → accept x m s w + k + a.cost ≤ a.gross

theorem stand_iff (x i m s t k) :
    stand x i m s t k = true ↔ CanStand x i m s t k := by
  simp only [stand,CanStand,List.any_eq_true,List.all_eq_true,options_iff,possible_iff,
    decide_eq_true_eq]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro _
  omega

theorem blocked_iff (x i m s t k) :
    stand x i m s t k = false ↔
      ∀ a, Accessible x m s t a →
        ∃ w, Compatible x i t w ∧ a.gross < accept x m s w + k + a.cost := by
  rw [← Bool.not_eq_true,stand_iff]
  simp [CanStand,Int.not_le]

def weaker (x i m t) :=
  !stand x i m .creditor t 0 && stand x i m .debtor t 0

theorem weaker_iff (x i m t) :
    weaker x i m t = true ↔
      ¬ CanStand x i m .creditor t 0 ∧ CanStand x i m .debtor t 0 := by
  rw [weaker,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,stand_iff,stand_iff]



theorem preserve (x i m s k) (ord : x.first.through x.later = true)
    (keep : ∀ a, Accessible x m s x.first a → Accessible x m s x.later a)
    (h : stand x i m s x.first k = true) : stand x i m s x.later k = true := by
  obtain ⟨a,p,q⟩ := (stand_iff ..).mp h
  exact (stand_iff ..).mpr ⟨a,keep a p,fun w e =>
    q w ((possible_iff ..).mp (retained ord ((possible_iff ..).mpr e)))⟩



theorem gain_iff (x i m s k) :
    (stand x i m s x.first k = false ∧ stand x i m s x.later k = true) ↔
    (∀ a, Accessible x m s x.first a →
      ∃ w, Compatible x i x.first w ∧ a.gross < accept x m s w + k + a.cost) ∧
    CanStand x i m s x.later k := by
  rw [blocked_iff,stand_iff]

theorem gain_needs_change (x i m s k)
    (ord : x.first.through x.later = true)
    (prior : stand x i m s x.first k = false) (post : stand x i m s x.later k = true) :
    (∃ a, Accessible x m s x.later a ∧ ¬ Accessible x m s x.first a) ∨
      learns x i (stake x) = true := by
  obtain ⟨a,access,ok⟩ := (stand_iff ..).mp post
  by_cases h : Accessible x m s x.first a
  · obtain ⟨w,p,fail⟩ := (blocked_iff ..).mp prior a h
    refine Or.inr ((learns_iff _ _ _ ord).mpr ⟨values_subset _ _ _ ord,stake x w,
      (values_iff ..).mpr ⟨w,p,rfl⟩,fun u => ?_⟩)
    obtain ⟨v,c,e⟩ := (values_iff ..).mp u
    have eq : accept x m s v = accept x m s w := by cases s <;> simp [accept,e]
    have win := ok v c
    rw [eq] at win
    omega
  exact Or.inl ⟨a,access,h⟩



theorem too_costly (x i m s t k)
    (poor : ∀ a, Accessible x m s t a →
      a.gross < accept x m s (realized x i) + k + a.cost) :
    stand x i m s t k = false :=
  (blocked_iff ..).mpr fun a h =>
    ⟨_,(possible_iff ..).mp (actual_possible ..),poor a h⟩

end Dogma.Redress.Cap.LaterBargain
