import Dogma.WindupPortionBook
set_option autoImplicit false
namespace Dogma.Windup.Portions
open Cession Cession.Mail




structure Line where
  original : Item Delivery
  designated : Nat
  kept : Nat
  bought : Nat
  misdirected : Nat
  deriving DecidableEq, Repr

def upto : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: upto n

theorem upto_iff (k n) : k ∈ upto n ↔ k ≤ n := by
  induction n with
  | zero => simp [upto]
  | succ n ih => simp only [upto,List.mem_cons,ih]; omega

def options (u : Ticket) :=
  match u.toBuyer with
  | none => upto u.cash.what.units
  | some n => if n ≤ u.cash.what.units then [n] else []

theorem options_iff (u n) : n ∈ options u ↔
    n ≤ u.cash.what.units ∧ (∀ k, u.toBuyer = some k → n = k) := by
  cases e : u.toBuyer with
  | none => simp [options,e,upto_iff]
  | some k =>
    by_cases c : k ≤ u.cash.what.units
    · simp [options,e,c]
      exact fun g => g ▸ c
    simp [options,e,c]
    omega

def post (f : File) (x : Item Delivery) (n : Nat) : Line :=
  let m := f.sale.move
  let old := x.what.recipient == m.old
  let now := x.what.recipient == m.next || (old && !seen f.inbox x.time m)
  let k := if old then x.what.units-n else 0
  let a := if now then n else 0
  ⟨x,n,k,a,x.what.units-(k+a)⟩



instance noticeChoice (b : Box) (m : Move) (t : Moment) :
    Decidable (∀ l ∈ b.letters, ¬ Effective b.view m t l) :=
  decidable_of_iff (seen b t m = false) (by simp [← Bool.not_eq_true,notified])

def Posted (f : File) (u : Ticket) (z : Line) :=
  let x := u.cash
  let m := f.sale.move
  z.original = x ∧ z.designated ≤ x.what.units ∧
  (∀ k, u.toBuyer = some k → z.designated = k) ∧
  (if x.what.recipient = m.old then z.kept + z.designated = x.what.units else z.kept = 0) ∧
  (if x.what.recipient = m.next ∨
       (x.what.recipient = m.old ∧ ∀ l ∈ f.inbox.letters, ¬ Effective f.inbox.view m x.time l)
   then z.bought = z.designated else z.bought = 0) ∧
  z.kept + z.bought + z.misdirected = x.what.units

def lines (f : File) (u : Ticket) := (options u).map (post f u.cash)

theorem lines_iff (f u z) : z ∈ lines f u ↔ Posted f u z := by
  have silent : (∀ l ∈ f.inbox.letters, ¬ Effective f.inbox.view f.sale.move u.cash.time l) ↔
      seen f.inbox u.cash.time f.sale.move = false := by
    simp [← Bool.not_eq_true,notified]
  simp only [lines,List.mem_map,options_iff,Posted,silent]
  constructor
  · rintro ⟨n,⟨le,orig⟩,rfl⟩
    refine ⟨rfl,le,orig,?_⟩
    simp only [post,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
    split <;> split <;> omega
  intro h
  refine ⟨z.designated,⟨h.2.1,h.2.2.1⟩,?_⟩
  obtain ⟨x,n,k,a,b⟩ := z
  obtain ⟨rfl,le,_,p,q,r⟩ := h
  simp only [post,Line.mk.injEq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at *
  split at p <;> split at q <;> simp_all <;> omega

inductive Correct (f : File) : List Ticket → List Line → Prop
  | nil : Correct f [] []
  | cons {u us z zs} : Posted f u z → Correct f us zs → Correct f (u :: us) (z :: zs)

def paths (f : File) : List Ticket → List (List Line)
  | [] => [[]]
  | u :: us => (lines f u).bind fun z => (paths f us).map (z :: ·)

theorem branches {α β : Type} (xs : List α) (g : α → List β) (z : β) :
    z ∈ xs.bind g ↔ ∃ x ∈ xs, z ∈ g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change z ∈ g x ++ xs.bind g ↔ _
    rw [Joint.append,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (a|⟨w,m,t⟩)
      · exact ⟨x,Or.inl rfl,a⟩
      exact ⟨w,Or.inr m,t⟩
    rintro ⟨w,rfl|m,t⟩
    · exact .inl t
    exact .inr ⟨w,m,t⟩

theorem paths_iff (f us zs) : zs ∈ paths f us ↔ Correct f us zs := by
  induction us generalizing zs with
  | nil =>
    have one : zs ∈ ([[]] : List (List Line)) ↔ zs = [] := by simp
    rw [paths,one]
    exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; rfl⟩
  | cons u us ih =>
    simp only [paths,branches,List.mem_map,lines_iff,ih]
    constructor
    · rintro ⟨z,a,xs,b,rfl⟩; exact .cons a b
    intro h
    cases h with
    | cons p q => exact ⟨_,p,_,q,rfl⟩

theorem identified (f us zs) (ok : Correct f us zs) :
    zs.map Line.original = us.map Ticket.cash := by
  induction ok with
  | nil => rfl
  | cons p _ ih => simp only [List.map_cons,p.1,ih]

theorem inhabited (f us) (h : ∀ u ∈ us, Proper f u) :
    ∃ zs, Correct f us zs := by
  induction us with
  | nil => exact ⟨[],.nil⟩
  | cons u us ih =>
    obtain ⟨ys,y⟩ := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    have v : ∃ n, n ∈ options u := by
      cases c : u.toBuyer with
      | none => exact ⟨0,(options_iff ..).mpr ⟨Nat.zero_le _,by simp [c]⟩⟩
      | some n => exact ⟨n,(options_iff ..).mpr ⟨(h u (by simp)).2.2.2.2.1 n c,by simp [c]⟩⟩
    obtain ⟨n,a⟩ := v
    exact ⟨_,.cons ((lines_iff ..).mp (List.mem_map_of_mem _ a)) y⟩

end Dogma.Windup.Portions
