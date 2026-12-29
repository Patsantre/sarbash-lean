import Dogma.CaptionScope
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Routes.JointPrincipal.Caption.Scope
open Tape

def againstP : Doc → Parts
  | .ask .debtor .. | .pay .debtor .. => ⟨0,0⟩
  | .ask .surety _ y | .both _ _ _ y | .pay .surety _ _ y => y

def permitted (f : File) (d : Doc) :=
  keep f (againstP d) == againstP d

theorem permitted_iff (f d) : permitted f d = true ↔ Supported f (againstP d) := by
  rw [permitted,beq_iff_eq,keep_iff]

def audit (f : File) (t : Moment) (es : List Named) :=
  ready f && f.packet.cut.through t && Trace.ordered (lines es) &&
    Trace.ordered (receipts (lines es)) &&
    (lines es).all (checkRow f.columns) &&
    (es.all fun e => e.second == f.component) && (lines es).all fun e => permitted f e.what

structure Admitted (f : File) (t : Moment) (es : List Named) : Prop where
  opening : Opening f
  cut : f.packet.cut.through t=true
  order : Trace.Admissible (lines es)
  refs : Trace.Admissible (receipts (lines es))
  rows : ∀ e∈lines es, Documented f.columns e
  kind : ∀ e∈es, e.second=f.component
  scope : ∀ e∈lines es, Supported f (againstP e.what)

theorem audit_iff (f t es) : audit f t es=true ↔ Admitted f t es := by
  have doc (e) : checkRow f.columns e=true ↔ Documented f.columns e := by
    simp [checkRow,Documented,directed_iff,and_assoc]
  simp only [audit,Bool.and_eq_true,ready_iff,Trace.ordered_iff,List.all_eq_true,doc,
    permitted_iff,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g,h⟩ => ⟨a,b,c,d,e,g,h⟩,fun ⟨a,b,c,d,e,g,h⟩ => ⟨a,b,c,d,e,g,h⟩⟩

def evaluate (f : File) (t : Moment) (es : List Named) : Option State :=
  let xs := seen t es
  if audit f t xs then play (beginAt f.columns) (lines xs) else none

def Allowed (f : File) (t : Moment) (es : List Named) (w : State) :=
  Admitted f t (seen t es) ∧ Path (beginAt f.columns) (lines (seen t es)) w

theorem evaluate_iff (f t es w) : evaluate f t es=some w ↔ Allowed f t es w := by
  have h : Covered (beginAt f.columns) := ⟨Nat.le_refl _,Nat.le_refl _⟩
  cases a : audit f t (seen t es) <;> simp [evaluate,Allowed,← audit_iff,a,play_iff h]

theorem previous (f t es) (a : main f = true) (b : more f = true) :
    evaluate f t es = Caption.evaluate f t es := by
  have u (xs) : audit f t xs = Caption.audit f t xs := by
    apply Bool.eq_iff_iff.mpr
    rw [audit_iff,Caption.audit_iff]
    exact ⟨fun h => ⟨(full f a b).mp h.opening,h.cut,h.order,h.refs,h.rows,h.kind⟩,
      fun h => ⟨(full f a b).mpr h.opening,h.cut,h.order,h.refs,h.rows,h.kind,by simp [Supported,a,b]⟩⟩
  simp only [evaluate,Caption.evaluate,u]

theorem preserved {f t es z} (g : Caption.evaluate f t es = some z) : evaluate f t es = some z := by
  have h := ((Caption.evaluate_iff ..).mp g).1.opening
  have e := h.main.2.2.2.2.2.2.2.1
  rw [h.capital] at e
  rw [previous f t es e h.extra.2.2.2.2.2.2.2.1,g]

theorem accounts {f t es z} (h : evaluate f t es=some z) :
    Statement f.columns.due.capital z.capital Parts.capital (lines (seen t es)) ∧
    Statement f.columns.due.interest z.interest Parts.interest (lines (seen t es)) := by
  have a := ((evaluate_iff ..).mp h).2
  obtain ⟨b,c⟩ := limits (z:=beginAt f.columns) ⟨Nat.le_refl _,Nat.le_refl _⟩ a
  exact ⟨statement b,statement c⟩

theorem covered {f t es z} (h : evaluate f t es=some z) : Covered z :=
  ⟨(accounts h).1.full,(accounts h).2.full⟩

theorem byTitle {f t es z} (h : evaluate f t es=some z) (s) :
    (credited f.columns z s).total+(extra z s).total=money s (lines (seen t es)) := by
  rw [breakdown ((evaluate_iff ..).mp h).1.rows,←(accounts h).1.ledger,←(accounts h).2.ledger]
  simp only [Parts.total,credited,extra];omega

theorem zero (es : List Row) (c : Column)
    (u : ∀ e ∈ es, c (againstP e.what) = 0) : received .surety c es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := u e (.head _)
    rw [received,ih (fun x m => u x (.tail _ m)),Nat.add_zero]
    cases a : e.what with
    | ask s w x => cases s <;> rfl
    | both => rfl
    | pay s r m q =>
      cases s
      · rfl
      rw [a] at h
      exact h

theorem paidWithin {f t es z} (h : evaluate f t es=some z) :
    Supported f (credited f.columns z .surety) ∧ Supported f (extra z .surety) := by
  have a := (accounts h).1.ledger .surety
  have b := (accounts h).2.ledger .surety
  have u := ((evaluate_iff ..).mp h).1.scope
  have l (e : main f = false) := zero _ Parts.capital (fun x m => (u x m).1 e)
  have r (e : more f = false) := zero _ Parts.interest (fun x m => (u x m).2 e)
  unfold Supported credited extra
  dsimp only
  constructor <;> constructor <;> intro e
  · have := a.trans (l e);omega
  · have := b.trans (r e);omega
  · have := a.trans (l e);omega
  · have := b.trans (r e);omega

theorem ceiling {f t es z} (h : evaluate f t es=some z) :
    (credited f.columns z .debtor).total + (credited f.columns z .surety).total +
       (left z).total=f.due.total ∧
    (credited f.columns z .surety).total ≤ (bond f .surety).units ∧
    (∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+(credited f.columns z .surety).total≤n) := by
  have a := (accounts h).1.shared
  have b := (accounts h).2.shared
  have p := (keep_iff ..).mpr (paidWithin h).1
  have cap : (credited f.columns z .surety).total ≤ (keep f f.due).total := by
    rw [←p]
    cases u : main f <;> cases v : more f <;>
      simp only [keep,u,v,Parts.total,credited,File.due,if_true,Bool.false_eq_true,if_false] <;> omega
  exact ⟨by simp only [Parts.total,credited,left,File.due];omega,cap,
    fun n e => Nat.le_trans (Nat.add_le_add_left cap _) (((evaluate_iff ..).mp h).1.opening.funds n e)⟩

end Dogma.Personal.Routes.JointPrincipal.Caption.Scope
