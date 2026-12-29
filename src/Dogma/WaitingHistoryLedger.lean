import Dogma.AuthorityStatements




set_option autoImplicit false
namespace Dogma.WaitingHistory
open Verification Verification.CitizenWait Verification.CitizenWait.Share
open Redress.Delay (Part Calendar openAt)

abbrev Log := List (Item Delivery)

def seen (es : Log) (t : Moment) := es.filter fun x => x.time.through t



def journal (f : File) (es : Log) (t : Moment) :=
  f.basis == .document && f.calendar.stops.isEmpty &&
  Trace.ordered (seen es t) && es.all (fun x => matchAt f x t)

def Journal (f : File) (es : Log) (t : Moment) :=
  f.basis = .document ∧ f.calendar.stops = [] ∧ Trace.Admissible (seen es t) ∧
  ∀ x ∈ es, Suitable f x t

theorem journal_iff (f es t) : journal f es t = true ↔ Journal f es t := by
  cases h : f.calendar.stops <;>
    simp [journal,Journal,h,List.isEmpty,Trace.ordered_iff,List.all_eq_true,matchAt_iff,and_assoc]

theorem journal_single (f x t) : Journal f [x] t ↔ Suitable f x t := by
  have a : Trace.Admissible (seen [x] t) := (Trace.ordered_iff ..).mp (by
    cases h : x.time.through t <;> simp [seen,h,Trace.ordered])
  simp [Journal,a]
  exact ⟨fun h => h.2.2,fun h => ⟨h.1,h.2.2.1,h⟩⟩


theorem authority_iff (f x s) : authority f x s = true ↔
    (f.p.identified = true ∧ f.p.person = f.p.named) ∧ Issued f x.time s := by
  simp only [authority,Bool.and_eq_true,Verification.known_iff,force_iff]

def amount (f : File) (s : Bool) (t : Moment) (x : Item Delivery) :=
  if x.time.through t && authority f x s then x.what.units else 0

def total (f : File) (s : Bool) (t : Moment) : Log → Nat
  | [] => 0
  | x :: xs => amount f s t x + total f s t xs

def funds (f : File) (es : Log) (s : Bool) (t : Moment) :=
  settle f.p.bond.units (total f s t es)



theorem volume_eq (f es s t) (ok : ∀ x ∈ es, Suitable f x t) :
    total f s t es = volume (Company.proposed f.p) t (es.filter fun x => authority f x s) := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => ok y (.tail _ hy))
    have good : x.time.through t = true → (Company.proposed f.p).direct x = true :=
      fun h => (direct_iff ..).mpr (((ok x (.head _)).2.2.2 h).2.2.2.1)
    cases a : authority f x s <;> cases h : x.time.through t <;>
      simp [List.filter,total,amount,volume,a,h,tail,good]

theorem balance_eq (f es s t) (ok : Journal f es t) :
    funds f es s t = balance (Company.proposed f.p) t (es.filter fun x => authority f x s) := by
  unfold funds
  rw [volume_eq f es s t ok.2.2.2]
  rfl

theorem funds_iff (f es s t a) (ok : Journal f es t) :
    funds f es s t = a ↔ ∃ k,
      Received (Company.proposed f.p) t (es.filter fun x => authority f x s) k ∧
      Balances f.p.bond.units k a := by
  rw [balance_eq f es s t ok,balance_iff]
  rfl

theorem funds_single (f x s t) : funds f [x] s t = credit f x t s := by
  simp [funds,total,amount,credit]



def marks (f : File) (s : Bool) (t : Moment) : Nat → Log → List (Part × Moment)
  | _, [] => []
  | lo, x :: xs =>
    let hi := min f.p.bond.units (lo + amount f s t x)
    let rest := marks f s t hi xs
    if lo < hi then (⟨lo,hi⟩,x.time) :: rest else rest

def calendar (f : File) (es : Log) (s : Bool) (t : Moment) : Calendar :=
  {f.calendar with stops := marks f s t 0 es}

private theorem afterMarks (f : File) (s : Bool) (t : Moment) (es : Log) (n lo : Nat)
    (upper : n < f.p.bond.units) (lower : lo ≤ n) :
    ((marks f s t lo es).all (fun p => !p.1.covers n || t.earlier p.2)) = true ↔
    lo + total f s t es ≤ n := by
  induction es generalizing lo with
  | nil => simp [marks,total,lower]
  | cons x xs ih =>
    simp only [marks,total]
    by_cases reaches : lo + amount f s t x ≤ n
    · have m : min f.p.bond.units (lo + amount f s t x) = lo + amount f s t x := by omega
      rw [m]
      split <;> simp only [List.all_cons,Bool.and_eq_true,ih _ reaches,←Nat.add_assoc]
      simp [Part.covers,reaches]
    · have pos : lo < min f.p.bond.units (lo + amount f s t x) := by omega
      have hit : n < min f.p.bond.units (lo + amount f s t x) := by omega
      have passed : x.time.through t = true := by
        cases h : x.time.through t
        · simp [amount,h,lower] at reaches
        · rfl
      have ended : t.earlier x.time = false := by
        apply Bool.eq_false_iff.mpr
        simp only [Ne,Moment.before_iff,Moment.through_iff] at passed ⊢
        omega
      simp [pos,Part.covers,hit,lower,ended]
      omega

theorem open_iff (f es s t n) (same : f.calendar.debt = f.p.bond) :
    openAt (calendar f es s t) n t = true ↔
    (funds f es s t).credited ≤ n ∧ n < f.p.bond.units := by
  simp only [openAt,calendar,same,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : n < f.p.bond.units
  · rw [afterMarks f s t es n 0 h (Nat.zero_le n)]
    simp only [funds,settle]
    omega
  · simp [h]

theorem calendar_single (f x s t) :
    calendar f [x] s t = (posted f x t s).calendar := by
  simp only [calendar,marks,Nat.zero_add,posted,credit,settle,amount,
    Nat.pos_iff_ne_zero,ite_not]

private theorem laterMarks (f : File) (s : Bool) (u t : Moment) (es : Log) (n lo : Nat)
    (later : ∀ x ∈ es, u.earlier x.time = true) :
    (marks f s t lo es).all (fun p => !p.1.covers n || u.earlier p.2) = true := by
  induction es generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (later := fun y m => later y (.tail _ m))
    simp only [marks]
    split <;> simp only [List.all_cons,later x (.head _),Bool.or_true,Bool.true_and,rest]

private theorem sameMarks (f : File) (s : Bool) (u t : Moment) (es : Log) (n lo : Nat)
    (before : u.through t = true) (order : Trace.Admissible (seen es t)) :
    (marks f s t lo es).all (fun p => !p.1.covers n || u.earlier p.2) =
    (marks f s u lo es).all (fun p => !p.1.covers n || u.earlier p.2) := by
  induction es generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    have mono (y : Moment) (h : y.through u = true) : y.through t = true := by
      simp only [Moment.through_iff] at before h ⊢
      omega
    by_cases mid : x.time.through t = true ∧ ¬x.time.through u = true
    · simp only [seen,List.filter_cons,mid.1,if_true] at order
      cases order with
      | cons _ _ _ sep =>
        have later : ∀ y ∈ x::xs, u.earlier y.time = true := by
          intro y m
          have nx := mid.2
          have ny : ¬y.time.through u = true := by
            intro earlier
            rcases List.mem_cons.mp m with rfl|tail
            · exact nx earlier
            have lt := (sep y (List.mem_filter.mpr ⟨tail,mono _ earlier⟩)).2
            simp only [Moment.through_iff] at nx earlier
            omega
          simp only [Moment.through_iff,Moment.before_iff] at ny ⊢
          omega
        rw [laterMarks f s u t _ n lo later,laterMarks f s u u _ n lo later]
    · have same : x.time.through t = x.time.through u :=
        Bool.eq_iff_iff.mpr ⟨fun h => by
          cases e : x.time.through u
          · exact (mid ⟨h,by simp [e]⟩).elim
          · rfl,mono _⟩
      have ord : Trace.Admissible (seen xs t) := by
        cases a : x.time.through t <;> simp [seen,List.filter_cons,a] at order
        · exact order
        · cases order with | cons _ _ tail _ => exact tail
      have eq : amount f s t x = amount f s u x := by simp only [amount,same]
      simp only [marks,eq]
      split <;> simp only [List.all_cons,ih (order := ord)]



theorem earlier_iff (f es s u t n) (ok : Journal f es t)
    (same : f.calendar.debt = f.p.bond) (before : u.through t = true) :
    openAt (calendar f es s t) n u = true ↔
    (funds f es s u).credited ≤ n ∧ n < f.p.bond.units := by
  rw [←open_iff f es s u n same]
  simp only [openAt,calendar,sameMarks f s u t es n 0 before ok.2.2.1]

end Dogma.WaitingHistory
