import Dogma.WaiverPathsAccount
import Dogma.MercyAdvantage
set_option autoImplicit false

namespace Dogma.Mercy.WaiverPaths
open Milestones (posted lift)
open Notice (Sheet Accounting)




structure Outlook where
  file : File
  now : Moment
  horizon : Moment
  underPact : List Rows
  withoutPact : List Forecast.Entries

def path (o : Outlook) (xs : Rows) : File :=
  {o.file with events:=posted o.file.toBook o.now ++ xs}

def acceptable (o : Outlook) (xs : Rows) :=
  xs.all (fun x => o.now.earlier x.time && x.time.through o.horizon) &&
    check (path o xs) o.horizon

def Possible (o : Outlook) (xs : Rows) :=
  (∀ x ∈ xs, o.now.earlier x.time=true ∧ x.time.through o.horizon=true) ∧
    Usable (path o xs) o.horizon

theorem possible_iff (o xs) : acceptable o xs=true ↔ Possible o xs := by
  simp only [acceptable,Possible,Bool.and_eq_true,List.all_eq_true,check_iff]

def ready (o : Outlook) :=
  check o.file o.now && signed o.file o.now && o.now.earlier o.horizon &&
    paid o.file o.now==0 && o.underPact != [] && o.withoutPact != [] &&
    o.underPact.all (acceptable o) &&
    o.withoutPact.all (fun xs => acceptable o (xs.map lift))

def Comparable (o : Outlook) :=
  Usable o.file o.now ∧ Agreed o.file o.now ∧ o.now.earlier o.horizon=true ∧
  Received o.file.proposed.original o.now (Milestones.money o.file.events) 0 ∧
  o.underPact≠[] ∧ o.withoutPact≠[] ∧ (∀ xs ∈ o.underPact, Possible o xs) ∧
  ∀ xs ∈ o.withoutPact, Possible o (xs.map lift)

theorem ready_iff (o) : ready o=true ↔ Comparable o := by
  simp only [ready,Comparable,Bool.and_eq_true,check_iff,signed_iff,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,possible_iff,paid,←received_iff,and_assoc]


def Short (b : Bond) (d : Moment) (xs : List Forecast.Entries) (k : Nat) :=
  ∃ es ∈ xs, ∃ n, Received b d es n ∧ min b.units n<k

def short (b : Bond) (d : Moment) (xs : List Forecast.Entries) (k : Nat) :=
  xs.any fun es => decide ((balance b d es).credited<k)

theorem short_iff (b d xs k) : short b d xs k=true ↔ Short b d xs k := by
  simp [short,Short,balance,settle,List.any_eq_true,←received_iff]



theorem forecast_iff (s : Forecast.Situation) :
    Short s.terms.principal s.atCut s.counterfactual s.terms.principal.units ↔
      Forecast.danger s=true := by
  rw [Forecast.possible]
  have less (a b : Nat) : min a b<a ↔ b<a := by omega
  simp only [Short,less,Forecast.Exposed]

def Ledger (f : File) (c : Moment) (z : Sheet) :=
  Usable f c ∧
  ((NoTrigger f c ∧ Accounting f.proposed.original.units 0 (paid f c) 0 z) ∨
    ∃ t, FirstAt f c t ∧ Accounting f.proposed.original.units (paid f t) (paid f c)
      f.proposed.agreement.remission z)

theorem ledger_iff (f c z) : (∃ d, account f c=some (d,z)) ↔ Ledger f c z := by
  constructor
  · rintro ⟨d,h⟩
    cases d with
    | none =>
      obtain ⟨v,r⟩ := (pending_iff ..).mp h
      exact ⟨v,.inl r⟩
    | some t =>
      obtain ⟨v,r⟩ := (granted_iff ..).mp h
      exact ⟨v,.inr ⟨t,r⟩⟩
  · rintro ⟨v,r|⟨t,r⟩⟩
    · exact ⟨none,(pending_iff ..).mpr ⟨v,r⟩⟩
    · exact ⟨some t,(granted_iff ..).mpr ⟨v,r⟩⟩

def covers (o : Outlook) (k : Nat) (xs : Rows) :=
  match account (path o xs) o.horizon with
  | none => false
  | some (_,z) => decide (k≤z.received)

theorem covers_iff (o k xs) : covers o k xs=true ↔
    ∃ z, Ledger (path o xs) o.horizon z ∧ k≤z.received := by
  simp only [←ledger_iff,covers]
  cases h : account (path o xs) o.horizon with
  | none => simp
  | some p =>
    obtain ⟨d,z⟩ := p
    simp

def Safer (o : Outlook) (k : Nat) :=
  Short o.file.proposed.original o.horizon o.withoutPact k ∧
  ∀ xs ∈ o.underPact, ∃ z, Ledger (path o xs) o.horizon z ∧ k≤z.received

def benefit (o : Outlook) (k : Nat) : Option Bool :=
  if ready o then
    some (short o.file.proposed.original o.horizon o.withoutPact k &&
      o.underPact.all (covers o k))
  else none

theorem benefit_iff (o k b) : benefit o k=some b ↔
    Comparable o ∧ (b=true ↔ Safer o k) := by
  have a : (short o.file.proposed.original o.horizon o.withoutPact k &&
      o.underPact.all (covers o k))=true ↔ Safer o k := by
    simp only [Safer,Bool.and_eq_true,short_iff,List.all_eq_true,covers_iff]
  rw [←a,←ready_iff]
  unfold benefit
  cases ready o <;> cases b <;>
    cases (short o.file.proposed.original o.horizon o.withoutPact k &&
      o.underPact.all (covers o k)) <;> simp

theorem unassessed_iff (o k) : benefit o k=none ↔ ¬Comparable o := by
  rw [←ready_iff]
  cases h : ready o <;> simp [benefit,h]




def floorOf {α : Type} (p : α → Nat) : List α → Nat
  | [] => 0
  | [x] => p x
  | x::y::xs => min (p x) (floorOf p (y::xs))

theorem floor_iff {α : Type} (p : α → Nat) (xs : List α) (k : Nat) (h : xs≠[]) :
    k≤floorOf p xs ↔ ∀ x ∈ xs, k≤p x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [floorOf]
    | cons y ys =>
      rw [floorOf,Nat.le_min,ih (by simp)]
      simp only [List.forall_mem_cons]

def ordinary (o : Outlook) (es : Forecast.Entries) :=
  (balance o.file.proposed.original o.horizon es).credited

def credited (o : Outlook) (xs : Rows) : Nat :=
  match account (path o xs) o.horizon with
  | some (_,z) => z.received
  | none => 0

theorem credited_iff {o xs} (p : Possible o xs) (n : Nat) :
    credited o xs=n ↔ ∃ z, Ledger (path o xs) o.horizon z ∧ z.received=n := by
  simp only [credited,←ledger_iff]
  cases h : account (path o xs) o.horizon with
  | none => exact False.elim (((inspect_iff ..).mp h) p.2)
  | some pair => cases pair; simp

def band (o : Outlook) :=
  if ready o then some (floorOf (ordinary o) o.withoutPact, floorOf (credited o) o.underPact)
  else none

theorem threshold (o k) : benefit o k=some true ↔
    ∃ lo hi, band o=some (lo,hi) ∧ lo<k ∧ k≤hi := by
  by_cases h : Comparable o
  · have v := (ready_iff ..).mpr h
    obtain ⟨_,_,_,_,a,b,u,_⟩ := h
    have base : short o.file.proposed.original o.horizon o.withoutPact k=true ↔
        floorOf (ordinary o) o.withoutPact<k := by
      rw [←Nat.not_le,floor_iff _ _ _ b]
      simp [short,ordinary,List.any_eq_true]
    have actual : o.underPact.all (covers o k)=true ↔ k≤floorOf (credited o) o.underPact := by
      rw [floor_iff _ _ _ a,List.all_eq_true]
      have eq (xs) (m : xs ∈ o.underPact) : covers o k xs=true ↔ k≤credited o xs := by
        obtain ⟨z,g,w⟩ := (credited_iff (u xs m) _).mp rfl
        obtain ⟨d,e⟩ := (ledger_iff ..).mpr g
        simp [covers,e,w]
      exact ⟨fun r xs m => (eq xs m).mp (r xs m),fun r xs m => (eq xs m).mpr (r xs m)⟩
    simp only [benefit,band,v,if_true,Option.some.injEq,Bool.and_eq_true,
      base,actual,Prod.mk.injEq]
    constructor
    · exact fun g => ⟨_,_,⟨rfl,rfl⟩,g⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,g⟩
      exact g
  · have bad := mt (ready_iff o).mp h
    simp [band,benefit,bad]

theorem no_cash {o xs z} (m : xs ∈ o.underPact)
    (w : Ledger (path o xs) o.horizon z) (zero : z.received=0) (k : Nat) :
    benefit o k≠some true := by
  intro b
  obtain ⟨_,r⟩ := (benefit_iff ..).mp b
  obtain ⟨⟨_,_,_,_,lt⟩,g⟩ := r.mp rfl
  obtain ⟨y,l,le⟩ := g xs m
  obtain ⟨d,h⟩ := (ledger_iff ..).mpr w
  obtain ⟨e,j⟩ := (ledger_iff ..).mpr l
  rw [h] at j
  have same := (Prod.mk.inj (Option.some.inj j)).2
  rw [←same,zero] at le
  omega

end Dogma.Mercy.WaiverPaths
