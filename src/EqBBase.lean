import Obligations.DebtAssumptionDefences
import Coupling
set_option autoImplicit false
namespace Compare.B
open Life Obligations.DebtAssumption
open Obligations.Surety (Moment)
open Obligations.PluralObligation (Account)
open Obligations.PluralObligation.Recourse (effectiveSetoff)
abbrev Row := Obligations.ClaimTransfer.Entry Nat (Posting Nat Nat Nat)
abbrev State (t : Terms) := Running Nat Nat t.principal


structure Basis where
  unit : Nat
  policy : Nat
  first : Moment
  cut : Moment
  contract : Nat
  pact : Nat
  version : Nat
  signers : Signers
  business : Business
  clause : Clause
  notBefore : Option Moment
  evidence : Facts Nat Nat
  exercise : Obligations.ClaimTransfer.ExerciseTerms

def stamp (e : Event) : Moment := ⟨e.day,e.order⟩

theorem stamp_before (x y : Event) : (stamp x).before (stamp y) = before x y := by
  by_cases h : x.day = y.day <;> simp [stamp,Moment.before,before,h]

def topOrder : List Event → Nat
  | [] => 0
  | x :: xs => max x.order (topOrder xs)

def closing (h : History) : Moment := ⟨h.asOf,topOrder h.events + 1⟩

theorem before_close {h : History} {e : Event} (m : e ∈ h.events) :
    (stamp e).before (closing h) = true ↔ e.day ≤ h.asOf := by
  have le (xs : List Event) (a : e ∈ xs) : e.order ≤ topOrder xs := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp a with eq | mem
      · subst x; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)
  have := le _ m
  simp [stamp,Moment.before,closing]
  constructor
  · rintro (a | ⟨a,_⟩)
    · exact Nat.le_of_lt a
    · exact Nat.le_of_eq a
  · intro a; by_cases b : e.day = h.asOf
    · exact .inr ⟨b,Nat.lt_succ_of_le this⟩
    · exact .inl (Nat.lt_of_le_of_ne a b)

def reference (t : Terms) (c : Basis) : Ref Nat Nat :=
  ⟨c.contract,t.debt,c.pact,c.version,t.creditor,t.original,t.incoming⟩

def agreement (t : Terms) (c : Basis) : Agreement Nat Nat :=
  ⟨reference t c,c.signers,c.business,c.clause,c.notBefore⟩

def source (t : Terms) (c : Basis) : Source Nat Nat Nat :=
  { contract := c.contract, time := c.first, exercise := c.exercise, through := c.cut
    claim := ⟨t.debt,t.original,t.creditor,c.unit,t.principal,true,.ordinary⟩ }

def ruling (t : Terms) (c : Basis) (m : Moment) :=
  (agreement t c).decide c.evidence m c.cut

theorem source_fields (t : Terms) (c : Basis) :
    (source t c).claim.quantity = t.principal ∧ (source t c).claim.id = t.debt ∧
    (source t c).claim.debtor = t.original ∧ (source t c).claim.creditor = t.creditor ∧
    (source t c).claim.item = c.unit ∧ (source t c).claim.monetary = true ∧
    (source t c).carried = [] ∧ (source t c).includeOpening = true ∧
    (agreement t c).ref.incoming = t.incoming := by
  repeat' first | exact rfl | constructor

inductive Effect where
  | cash (payer who units : Nat)
  | offset (against units : Nat)
  | idle
  deriving DecidableEq, Repr

def effect (t : Terms) (e : Event) : Effect :=
  match e.fact with
  | .paid p q w n => if q = t.creditor then .cash p w n else .idle
  | .offsetApplied w n => .offset w n
  | _ => .idle

def receipt (t : Terms) (c : Basis) (p w n : Nat) : Receipt Nat Nat Nat :=
  ⟨p,t.creditor,c.unit,n,if p = t.surety then .priorSurety c.policy w else .principal⟩

def cashRow (t : Terms) (c : Basis) (e : Event) (p w n : Nat) : Row :=
  ⟨e.debt,e.id,stamp e,.external (receipt t c p w n)⟩

def entry (t : Terms) (c : Basis) (e : Event) : Option Row :=
  match effect t e with
  | .cash p w n => some (cashRow t c e p w n)
  | _ => none

def journal (t : Terms) (c : Basis) (xs : List Event) : List Row :=
  xs.filterMap (entry t c)

def dossier (t : Terms) (c : Basis) (xs : List Event) : File Nat Nat Nat :=
  {debt := source t c,agreement := agreement t c,facts := c.evidence,journal := journal t c xs}

theorem entry_fields (t : Terms) (c : Basis) (e : Event) {p w n : Nat}
    (paid : e.fact = .paid p t.creditor w n) :
    entry t c e = some ⟨e.debt,e.id,⟨e.day,e.order⟩,
      .external ⟨p,t.creditor,c.unit,n,
        if p = t.surety then .priorSurety c.policy w else .principal⟩⟩ := by
  simp only [entry,effect,paid,ite_true]; rfl

theorem entry_origin (t : Terms) (c : Basis) {e : Event} {r : Row}
    (hit : entry t c e = some r) :
    ∃ p w n, e.fact = .paid p t.creditor w n ∧ r = cashRow t c e p w n := by
  cases h : e.fact <;> simp [entry,effect,h] at hit
  case paid p q w n =>
    by_cases eq : q = t.creditor
    · subst q; simp at hit; exact ⟨p,w,n,rfl, hit.symm⟩
    · simp [eq] at hit

def push (e : Event) (k : Nat) (xs : List (Moment × Nat)) :=
  if k > 0 then (stamp e,k) :: xs else xs


structure Totals where
  left : Nat
  excess : Nat := 0
  used : Nat := 0
  applied : Nat := 0
  dated : List (Moment × Nat) := []
  deriving DecidableEq

def advance (t : Terms) (v : Totals) (e : Event) : Totals :=
  match effect t e with
  | .idle => v
  | .cash p _ n =>
    let k := min v.left n
    ⟨v.left - n, v.excess + (n - v.left), v.used + (if p = t.surety then k else 0),
      v.applied + k, push e k v.dated⟩
  | .offset _ n => {v with left := v.left - n, applied := v.applied + min v.left n}

def totals (t : Terms) (xs : List Event) :=
  xs.foldl (advance t) {left := t.principal}

theorem totals_next (t : Terms) (xs : List Event) (e : Event) :
    totals t (xs ++ [e]) = advance t (totals t xs) e := by
  simp [totals,List.foldl_append]

def readOld {N : Nat} (s : Running Nat Nat N) : Totals :=
  ⟨s.account.remaining,s.excess,s.thirdPartyApplied,s.account.received,s.credited⟩

def dateLine (xs : List (Moment × Nat)) (l : Ledger.Line) :=
  push l.event (min l.prior l.cash) xs

def readZ (b : Ledger.Book) : Totals :=
  ⟨b.remaining,b.excess,b.creditedBy .surety,b.credited,b.entries.foldl dateLine []⟩

def start (t : Terms) : State t := {account := Account.start _}

def owes (t : Terms) (d : Decision) (w : Nat) : Bool :=
  (w == t.original && d.mode.owesOriginal) || (w == t.incoming && d.mode.owesIncoming)


def Proper (t : Terms) (c : Basis) (e : Event) : Prop :=
  match effect t e with
  | .idle => True
  | .cash p w _ => p ≠ t.creditor ∧ ∃ d, ruling t c (stamp e) = .ok d ∧
      owes t d w = true ∧ (if p = t.surety then p ≠ w else owes t d p = true)
  | .offset w _ => ∃ d, ruling t c (stamp e) = .ok d ∧ owes t d w = true

def seat (t : Terms) (x : Nat) : Fin 2 := if x == t.incoming then 1 else 0

def oldStep (t : Terms) (c : Basis) (s : State t) (e : Event) : Except Problem (State t) :=
  match effect t e with
  | .idle => .ok s
  | .cash p w n => do
    let d ← ruling t c (stamp e)
    (source t c).post (reference t c) (fun _ => none) s d e.id (stamp e) (receipt t c p w n)
  | .offset w n =>
    .ok {s with account := (effectiveSetoff s.account (seat t w) n).1}

def oldRun (t : Terms) (c : Basis) (s : State t) : List Event → Except Problem (State t)
  | [] => .ok s
  | e :: es => match oldStep t c s e with
    | .ok u => oldRun t c u es
    | .error err => .error err

theorem account_step {n face : Nat}
    (a : Account (.solidaryDebtors (n := n) (face := face))) (j : Fin n) (x : Nat) :
    a.creditable j x = min a.remaining x ∧
    (a.post j x).remaining = a.remaining - x ∧
    (a.post j x).received = a.received + min a.remaining x ∧
    (∀ i, (a.post j x).claimAmount i = a.remaining - x) ∧
    (effectiveSetoff a j x).2 = x - a.remaining := by
  have credit : a.creditable j x = min a.remaining x := by
    simp [Account.creditable, Account.claimAmount,Nat.min_comm]
  have c := a.conserved j x
  rw [credit] at c
  have r : (a.post j x).remaining = a.remaining - x := by omega
  refine ⟨credit,r,?_,fun _ => r,?_⟩
  · simp only [Account.post,Account.received,List.foldr]
    rw [credit,Nat.add_comm]
  · simp only [effectiveSetoff,credit]; omega

theorem old_step {t : Terms} {c : Basis} (s : State t) {e : Event} (ok : Proper t c e) :
    ∃ u, oldStep t c s e = .ok u ∧ readOld u = advance t (readOld s) e := by
  unfold oldStep advance
  unfold Proper at ok
  cases h : effect t e with
  | idle => exact ⟨s,rfl,rfl⟩
  | offset w n =>
    refine ⟨_,rfl,?_⟩
    obtain ⟨_,r,m,_⟩ := account_step s.account (seat t w) n
    simp only [effectiveSetoff, readOld, r, m]
  | cash p w n =>
    rw [h] at ok
    obtain ⟨ne,d,hd,hw,ow⟩ := ok
    have hx := account_step s.account (seat t p) n
    unfold seat at hx
    obtain ⟨k,r,m,_⟩ := hx
    have cap : ((Capacity.principal : Capacity Nat Nat) == .carried) = false := rfl
    have capP : ((Capacity.priorSurety c.policy w : Capacity Nat Nat) == .carried) = false := rfl
    unfold owes at ow
    by_cases hp : p = t.surety
    · unfold owes at hw
      have diff : (p == w) = false := by simpa [hp] using ow
      simp only [receipt,if_pos hp,hd,bind,Except.bind,Source.post,reference,source,
        capP, bne_self_eq_false,Bool.or_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,
        pure,Except.pure]
      simp [ne] at k r m ⊢
      split
      · rename_i bad
        simp at hw diff
        rcases bad with hbad | hbad
        · contradiction
        · rcases hw with ⟨_,_⟩ | ⟨_,_⟩ <;> simp_all
      refine ⟨_,rfl,?_⟩
      simp [readOld,r,k,m,push] <;> omega
    · simp only [if_neg hp] at ow
      simp only [receipt,if_neg hp,hd,bind,Except.bind,Source.post,reference,source,
        cap,bne_self_eq_false,Bool.or_false,Bool.false_or,Bool.false_eq_true,↓reduceIte,
        pure,Except.pure]
      simp [ne] at k r m ⊢
      split
      · rename_i bad
        simp at ow
        rcases ow with ⟨_,_⟩ | ⟨_,_⟩ <;> simp_all
      simp only [k]
      by_cases g : ¬p = t.incoming ∨ min s.account.remaining n = 0
      · rw [if_pos g]
        refine ⟨_,rfl,?_⟩
        simp [readOld,r,m,push] <;> omega
      · rw [if_neg g]
        refine ⟨_,rfl,?_⟩
        simp [readOld,r,m,push] <;> omega

theorem old_induction {t : Terms} {c : Basis} {xs : List Event}
    (ok : ∀ e ∈ xs, Proper t c e) (s : State t) :
    ∃ u, oldRun t c s xs = .ok u ∧ readOld u = xs.foldl (advance t) (readOld s) := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨v,step,hv⟩ := old_step s (ok e (by simp))
    obtain ⟨u,run,hu⟩ := ih (fun x hx => ok _ (by simp [hx])) v
    exact ⟨u,by rw [oldRun,step]; exact run,by rw [hu,hv]; rfl⟩

theorem old_total {t : Terms} {c : Basis} {xs : List Event}
    (ok : ∀ e ∈ xs, Proper t c e) :
    ∃ u, oldRun t c (start t) xs = .ok u ∧ readOld u = totals t xs := by
  obtain ⟨s,run,h⟩ := old_induction ok (start t)
  have zero : readOld (start t) = {left := t.principal} := by
    simp [readOld,start,Account.remaining,Account.received,Account.start]
  exact ⟨s,run,by rw [h,zero]; rfl⟩

end Compare.B
