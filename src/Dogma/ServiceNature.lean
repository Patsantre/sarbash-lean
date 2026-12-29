import Dogma.PartScheduleTests



set_option autoImplicit false
namespace Dogma.Instalments.Schedule.Ordinary

structure Facts where
  about : File
  stagedOnly : Evidence
  expected : Evidence
  interestsSafe : Evidence
  deriving Repr, DecidableEq

structure Result where
  duty : Evidence
  supporting : Bool
  remaining : Option Nat
  deriving Repr, DecidableEq

def bond (f : File) (k : Nat) (x : Facts) :=
  f.source == .service k && x.about == f

def fullExplanation (x : Facts) :=
  x.stagedOnly == .yes && x.expected == .yes && x.interestsSafe == .yes

def cause (x : Facts) (z : Review) :=
  if z.afterReceipt = 0 then Evidence.yes else x.stagedOnly

def actual (paid : Evidence) (z : Review) : Option Nat :=
  match paid with
  | .yes => some z.afterReceipt
  | .no => some z.before
  | .unknown | .conflict => none

def test (f : File) (k : Nat) (x : Facts) (past : List (Item Delivery)) (e : Item Delivery)
    (received : Evidence) : Option Result := do
  if bond f k x then
    let z ← answer f .overall past e
    return ⟨cause x z,fullExplanation x,actual received z⟩
  else none

def Report (x : Facts) (r : Evidence) (z : Review) (a : Result) : Prop :=
  (z.afterReceipt = 0 → a.duty = .yes) ∧
  (0 < z.afterReceipt → a.duty = x.stagedOnly) ∧
  (a.supporting = true ↔ x.stagedOnly = .yes ∧ x.expected = .yes ∧ x.interestsSafe = .yes) ∧
  a.remaining = actual r z

theorem report_iff (x r z a) :
    Result.mk (cause x z) (fullExplanation x) (actual r z) = a ↔ Report x r z a := by
  constructor
  · rintro rfl
    refine ⟨fun h => by simp [cause,h],fun h => by simp [cause, Nat.ne_of_gt h],?_,rfl⟩
    simp [fullExplanation,and_assoc]
  · cases a with
    | mk d s n =>
      rintro ⟨u,v,h,k⟩
      rw [Result.mk.injEq]
      refine ⟨?_,?_,k.symm⟩
      · unfold cause
        split
        next a => exact (u a).symm
        next a => exact (v (by omega)).symm
      · apply Bool.eq_iff_iff.mpr
        apply Iff.trans _ h.symm
        simp [fullExplanation,and_assoc]

theorem test_iff (f k x past e r a) :
    test f k x past e r = some a ↔ f.source = .service k ∧ x.about = f ∧
      ∃ z, answer f .overall past e = some z ∧ Report x r z a := by
  simp only [test,bind,Option.bind_eq_some,Defects.if_result,pure,Option.pure_def,
    Option.some.injEq,report_iff,bond,Bool.not_eq_false,Bool.and_eq_true,beq_iff_eq,and_assoc]

def left (r : Evidence) (paid after : Nat) : Option Nat :=
  match r with
  | .yes => some after
  | .no => some (paid+after)
  | .unknown | .conflict => none

theorem last_or_part {f k x past e r a} (ok : test f k x past e r = some a) :
    ∃ n tail, process f .overall past = some (n::tail) ∧
      Trace.Admissible (past++[e]) ∧ step f .overall past.length n tail e = true ∧
      (a.duty = .yes ↔ amount tail = 0 ∨ x.stagedOnly = .yes) ∧
      (a.duty = .no ↔ 0 < amount tail ∧ x.stagedOnly = .no) ∧
      (a.duty = .unknown ↔ 0 < amount tail ∧ x.stagedOnly = .unknown) ∧
      (a.duty = .conflict ↔ 0 < amount tail ∧ x.stagedOnly = .conflict) ∧
      a.remaining = left r e.what.units (amount tail) := by
  obtain ⟨_,_,z,h,u,v,_,m⟩ := (test_iff ..).mp ok
  obtain ⟨n,tail,w,t,b,_,_,_⟩ := qualified _ _ _ _ _ h
  have form : z.before = n + amount tail ∧ z.afterReceipt = amount tail := by
    unfold answer at h
    rw [w] at h
    simp only [bind,Option.bind,Option.some.injEq,Defects.if_result] at h
    obtain ⟨_,rfl⟩ := h
    simp [targets]
    omega
  have units := ((matchesSlot ..).mp b).2.2
  rw [form.2] at u v
  refine ⟨n,tail,w,t,b,?_⟩
  have p : a.duty = .yes ∧ amount tail = 0 ∨ a.duty = x.stagedOnly ∧ 0 < amount tail := by
    by_cases i : amount tail = 0
    · exact Or.inl ⟨u i,i⟩
    · have hi : 0 < amount tail := by omega
      exact Or.inr ⟨v hi,hi⟩
  have balance : a.remaining = left r e.what.units (amount tail) := by
    rw [m]
    cases r <;> simp [actual,left,form.1,form.2,units]
  rcases p with ⟨w',i⟩ | ⟨w',i⟩
  · simp [w',i] at balance ⊢
    exact balance
  · simp [w',i,balance,Nat.ne_of_gt i]

end Dogma.Instalments.Schedule.Ordinary
