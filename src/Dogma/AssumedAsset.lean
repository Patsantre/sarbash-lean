import Dogma.PledgeStatus


set_option autoImplicit false
namespace Dogma.Assumption.Protection.Property
open Obligations.DebtAssumption
open Defence (Time)
abbrev Sheet := SecurityFile Key Person
abbrev Change := AssetMove Key Person

structure Facts where
  deed : Sheet
  item : Key
  ready : Time
  cut : Time
  seen : Time
  complete : Evidence

def rows (x : Facts) :=
  x.deed.moves.filter (reaches .byHearing x.deed.ref x.item x.ready x.cut)

def Concerns (x : Facts) (m : Change) :=
  m ∈ x.deed.moves ∧ m.ref=x.deed.ref ∧ m.property=x.item ∧
  m.fromParty=x.deed.ref.original ∧ m.toParty=x.deed.ref.incoming ∧
  x.cut.before m.passed=false

theorem reference (x m) : m∈rows x ↔ Concerns x m := by
  simp [rows,List.mem_filter,reaches,Concerns,and_assoc]

def one (ms : List Change) := ms.all fun m => ms.all fun n => m.passed==n.passed

def proper (x : Facts) :=
  x.complete==.yes && fits .byHearing x.deed x.item x.ready x.cut x.seen && one (rows x)

def Good (x : Facts) :=
  x.complete=.yes ∧ fits .byHearing x.deed x.item x.ready x.cut x.seen=true ∧
   ∀ m,Concerns x m → ∀ n,Concerns x n → m.passed=n.passed

theorem domain (x) : proper x=true ↔ Good x := by
  simp [proper,Good,one,List.all_eq_true,reference,and_assoc]

def proven (x : Facts) :=
  (rows x).filter (fun m => !x.seen.before m.known)

def Passed (x : Facts) (t : Time) :=
  ∃ m,Concerns x m ∧ x.seen.before m.known=false ∧ m.passed=t

theorem found (x t) : Passed x t ↔ ∃ m∈proven x,m.passed=t := by
  simp [Passed,proven,List.mem_filter,reference,and_assoc]

inductive State where | missing | kept | passed (t : Time)
  deriving DecidableEq

def status (x : Facts) :=
  match proven x with
  | m::_ => State.passed m.passed
  | [] => if (rows x).isEmpty then .kept else .missing

theorem known (x t) (h : Good x) : status x=.passed t ↔ Passed x t := by
  rw [found]
  cases l : proven x with
  | nil => simp [status,l];split <;> simp
  | cons m ms =>
    simp only [status,l,State.passed.injEq]
    constructor
    · exact fun w => ⟨m,by simp,w⟩
    rintro ⟨n,i,rfl⟩
    have r (y) (k : y∈m::ms) : Concerns x y := by
      rw [←l] at k
      exact (reference ..).mp (List.mem_filter.mp k).1
    exact h.2.2 m (r m (by simp)) n (r n i)

theorem retained (x) : status x=.kept ↔ ¬∃ m,Concerns x m := by
  have l : (rows x).isEmpty=true ↔ ¬∃ m,Concerns x m := by
    simp only [←reference]
    cases rows x with
    | nil => simp [List.isEmpty]
    | cons m ms =>
      have a : ∃ n,n∈m::ms := ⟨m,by simp⟩
      rw [iff_true_intro a]
      simp [List.isEmpty]
  rw [←l]
  cases r : proven x with
  | nil => simp [status,r]
  | cons m ms =>
    have g : m∈proven x := by simp [r]
    have k := (reference ..).mp (List.mem_filter.mp g).1
    simp [status,r,l,show ∃ m,Concerns x m from ⟨_,k⟩]

theorem waiting (x) (h : Good x) :
    status x=.missing ↔ (∃ m,Concerns x m) ∧ ¬∃ t,Passed x t := by
  have n : (∃ m,Concerns x m) ↔ status x≠.kept := by rw [Ne,retained];simp
  rw [n];simp only [←fun t => known x t h]
  cases status x <;> simp

theorem atHearing (x) (h : Good x) :
    (∃ t,status x=.passed t) ↔
    maintained .quotation .byHearing x.deed x.item x.ready x.cut x.seen=some true := by
  simp only [maintained_iff,h.2.1,true_and,moved_iff,←found,known x _ h]
  simp [Passed,Concerns,and_assoc]
  constructor
  · rintro ⟨_,m,g,r,p,f,t,u,d,_⟩
    exact ⟨m,g,r,p,f,t,u,d⟩
  rintro ⟨m,g,r,p,f,t,u,d⟩
  exact ⟨_,m,g,r,p,f,t,u,d,rfl⟩
end Dogma.Assumption.Protection.Property
