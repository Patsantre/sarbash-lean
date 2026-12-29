import Dogma.SecondaryMembers



set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Secondary.Means.Instant.Presentation.Members.Receipts
open Capital

structure Attribution where
  item : Entry
  atTime : Moment
  toward : Evidence
  deriving Repr, DecidableEq

def relevant (e : Entry) (t : Moment) (m : Attribution) :=
  e.uid==m.item.uid && m.atTime.through t

def applies (xs : List Attribution) (e : Entry) (t : Moment) :=
  let ys := xs.filter (relevant e t)
  !ys.isEmpty && ys.all fun m => m.item==e && e.time.through m.atTime && m.toward==.yes

theorem purpose (xs e t) : applies xs e t=true ↔
    (∃ m∈xs,relevant e t m=true) ∧
    ∀ m∈xs,relevant e t m=true →
      m.item=e ∧ e.time.through m.atTime=true ∧ m.toward=.yes := by
  have seen (z : List Attribution) : (!z.isEmpty)=true ↔ ∃ w,w∈z := by
    cases z with
    | nil => simp [List.isEmpty]
    | cons a r => exact ⟨fun _ => ⟨a,.head _⟩,fun _ => rfl⟩
  simp [applies,seen,List.mem_filter,List.all_eq_true,and_assoc]

def rows (a : Company) (d : Demand) := (seen a d).filter (sameDebt a)
def principal (a : Company) := a.facts.principal.b

def confirmed (a : Company) (d : Demand) (xs : List Attribution) (e : Entry) :=
  let b := principal a
  e.what.recipient==b.creditor && e.what.object==b.object && decide (0<e.what.units) &&
    a.facts.birth.through e.time && e.time.earlier d.time &&
    (e.what.giver==b.debtor ||
      (decide (e.what.giver∈a.charter.owners) && e.what.giver != b.creditor &&
        applies xs e d.time))

def Confirmed (a : Company) (d : Demand) (xs : List Attribution) (e : Entry) :=
  e.what.recipient=(principal a).creditor ∧ e.what.object=(principal a).object ∧
    0<e.what.units ∧ a.facts.birth.through e.time=true ∧ e.time.earlier d.time=true ∧
    (e.what.giver=(principal a).debtor ∨
      (e.what.giver∈a.charter.owners ∧ e.what.giver≠(principal a).creditor ∧
       applies xs e d.time=true))

theorem proper (a d xs e) : confirmed a d xs e=true ↔ Confirmed a d xs e := by
  simp [confirmed,Confirmed,and_assoc]

def clear (a : Company) (d : Demand) (xs : List Attribution) :=
  Trace.ordered (seen a d) && (rows a d).all (confirmed a d xs)

theorem certified (a d xs) : clear a d xs=true ↔
    Trace.Admissible (seen a d) ∧
    ∀ e∈rows a d,Confirmed a d xs e := by
  simp [clear,List.all_eq_true,proper,Trace.ordered_iff]

theorem identified (a d e) : e∈rows a d ↔
    e∈a.tape ∧ e.time.through d.time=true ∧ e.deal=(principal a).deal ∧
    e.what.forKey=(principal a).key := by
  simp [rows,seen,sameDebt,List.mem_filter,and_assoc,principal]

theorem once (a d xs e u) (h : clear a d xs=true) (x : e∈rows a d) (y : u∈rows a d)
    (eq : e.uid=u.uid) : e=u :=
  Trace.unique_id (Trace.ordered_subset ((certified ..).mp h).1 (sameDebt a)) x y eq

structure Row where
  item : Entry
  applied : Nat
  deriving Repr, DecidableEq

def distribute : Nat → List Entry → List Row
  | _,[] => []
  | n,e::es => ⟨e,min n e.what.units⟩::distribute (n-e.what.units) es

def total : List Entry → Nat
  | [] => 0
  | e::es => e.what.units+total es
def sum : List Row → Nat
  | [] => 0
  | r::rs => r.applied+sum rs

theorem record (n es) : (distribute n es).map Row.item=es := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp [distribute,ih]

theorem credited (n es) : sum (distribute n es)=min n (total es) := by
  induction es generalizing n with
  | nil => simp [distribute,sum,total]
  | cons e es ih => simp only [distribute,sum,total,ih]; omega

theorem byOrder (n es r) : r∈distribute n es ↔
    ∃ pre post,es=pre++r.item::post ∧ r.applied=min (n-total pre) r.item.what.units := by
  induction es generalizing n with
  | nil =>
    simp [distribute]
    intro xs ys h
    cases xs <;> cases h
  | cons e es ih =>
    rw [distribute,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨pre,post,b,m⟩)
      · exact ⟨[],_,rfl,rfl⟩
      exact ⟨e::pre,post,by simp [b],by rw [total,←Nat.sub_sub];exact m⟩
    rintro ⟨_|⟨a,pre⟩,post,b,m⟩
    · simp [total] at b m
      left
      cases r
      simp_all
    · simp only [List.cons_append,List.cons.injEq] at b
      exact Or.inr ⟨pre,post,b.2,by rw [←b.1,total,←Nat.sub_sub] at m;exact m⟩

def sheet (a : Company) (d : Demand) := distribute (principal a).units (rows a d)
def current (a : Company) (d : Demand) := settle (principal a).units (total (rows a d))

theorem conserved (a d) :
    sum (sheet a d)=(current a d).credited ∧
    sum (sheet a d)+(current a d).openAmount=(principal a).units ∧
    sum (sheet a d)+(current a d).extra=total (rows a d) ∧
    ((current a d).openAmount=0 ∨ (current a d).extra=0) := by
  have g : sum (sheet a d)=(current a d).credited := credited ..
  rw [g]
  exact ⟨rfl,(settle_iff ..).mp rfl⟩
end Dogma.Secondary.Means.Instant.Presentation.Members.Receipts
