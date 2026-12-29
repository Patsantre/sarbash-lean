import Dogma.CrossedClaims
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5600000
namespace Dogma.Repeat.Crossed
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open GiftProposal.Partition (Line interval quote)
open ReturnBeforeExpense.PaperTotal (unit enabled visible indexed onSource)
open ReturnBeforeExpense (Version table)

open Inbox.Only (Part total)
open GiftProposal.Partition (Feasible)

inductive Test where | possible | certain deriving DecidableEq, Repr

def cap (b : Band) : Test → Nat
  | .possible => b.range.high
  | .certain => b.range.low

def fits (xs : List (Option Band)) (ps : List Part) (m : Test) (p : Part) :=
  decide (0<p.amount) && p.what==.restitution &&
    xs.any (fun r => r.any fun b => b.source==p.origin && b.debtor==p.fromDebtor &&
      b.creditor==p.against && decide (total p.origin ps ≤ cap b m))

def permit (xs : List (Option Band)) (ps : List Part) (m : Test) :=
  !ps.isEmpty && ps.all (fits xs ps m)

def ask (d : Dossier) (ds : List Split) (ps : List Part) (m : Test) :=
  let worlds := bounds d ds
  match m with
  | .possible => worlds.any (fun xs => permit xs ps m)
  | .certain => !worlds.isEmpty && worlds.all (fun xs => permit xs ps m)

def Fits (xs : List (Option Band)) (ps : List Part) (m : Test) (p : Part) :=
  0<p.amount ∧ p.what=.restitution ∧ ∃ b, some b ∈ xs ∧ b.source=p.origin ∧
    b.debtor=p.fromDebtor ∧ b.creditor=p.against ∧ total p.origin ps ≤ cap b m

theorem fits_iff (xs ps m p) : fits xs ps m p=true ↔ Fits xs ps m p := by
  simp only [fits,Fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.any_eq_true,and_assoc]
  constructor
  · rintro ⟨a,k,(r|b),y,g⟩
    · contradiction
    · exact ⟨a,k,b,y,by simpa [Option.any,and_assoc] using g⟩
  rintro ⟨a,k,b,y,g⟩
  exact ⟨a,k,some b,y,by simpa [Option.any,and_assoc] using g⟩

theorem permit_iff (xs ps m) : permit xs ps m=true ↔
    ps≠[] ∧ ∀ p ∈ ps, Fits xs ps m p := by
  cases ps <;> simp [permit,List.isEmpty,List.all_eq_true,fits_iff]

def Admissible (d : Dossier) (ds : List Split) (w : Version) (ps : List Part) (m : Test) :=
  ps≠[] ∧ ∀ p ∈ ps, Fits (lines d ds w) ps m p

theorem possible (d ds ps) : ask d ds ps .possible=true ↔
    ∃ z w, Record d z w ∧ Complete d (table d w) ds ∧ Admissible d ds w ps .possible := by
  rw [ask,List.any_eq_true]
  constructor
  · rintro ⟨xs,j,g⟩
    obtain ⟨z,w,r,h,rfl⟩ := (bounds_iff ..).mp j
    exact ⟨z,w,r,h,(permit_iff ..).mp g⟩
  rintro ⟨z,w,r,h,a⟩
  exact ⟨_,(bounds_iff ..).mpr ⟨z,w,r,h,rfl⟩,(permit_iff ..).mpr a⟩

theorem certain (d ds ps) : ask d ds ps .certain=true ↔
    (∃ z w, Record d z w ∧ Complete d (table d w) ds) ∧
    ∀ z w, Record d z w → Complete d (table d w) ds → Admissible d ds w ps .certain := by
  have populated (xs : List (List (Option Band))) : (!xs.isEmpty)=true ↔ ∃ x, x ∈ xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons a l => exact ⟨fun _ => ⟨a,by simp⟩,fun _ => rfl⟩
  rw [ask,Bool.and_eq_true,populated,List.all_eq_true]
  constructor
  · rintro ⟨⟨xs,i⟩,g⟩
    obtain ⟨z,w,r,h,_⟩ := (bounds_iff ..).mp i
    exact ⟨⟨z,w,r,h⟩,fun y v q b =>
      (permit_iff ..).mp (g _ ((bounds_iff ..).mpr ⟨y,v,q,b,rfl⟩))⟩
  rintro ⟨⟨z,w,r,h⟩,g⟩
  refine ⟨⟨_,(bounds_iff ..).mpr ⟨z,w,r,h,rfl⟩⟩,?_⟩
  intro xs m
  obtain ⟨y,v,q,b,rfl⟩ := (bounds_iff ..).mp m
  exact (permit_iff ..).mpr (g _ _ q b)

theorem exactAmount {d w a p b} (h : Supports d w a p b) (n : Nat) :
    let x := info d w a
    let good := Feasible x.expense b.filed p.lawful x.event.regained
    (n ≤ cap b .possible ↔ ∃ r, good r ∧ n ≤ r) ∧
    (n ≤ cap b .certain ↔ ∀ r, good r → n ≤ r) := by
  obtain ⟨_,_,_,_,l,u,all⟩ := h
  exact ⟨⟨fun e => ⟨_,u,e⟩,fun ⟨r,k,q⟩ => Nat.le_trans q (all r k).2⟩,
    ⟨fun e _ k => Nat.le_trans e (all _ k).1,fun e => e _ l⟩⟩

theorem noTwice {d ds z w ps m} (g : Record d z w) (h : Admissible d ds w ps m) :
    ∀ r ∈ ps, r.fromDebtor=d.terms.original ∧ r.against=d.terms.creditor ∧
    r.what=.restitution ∧ ∃ p ∈ ds, p.source=r.origin ∧
      ∃ x ∈ (table d w).items, x.event.source=r.origin ∧
      p.lawful+ReimbursementCost.repaid d r.origin+total r.origin ps ≤ x.expense := by
  intro r i
  obtain ⟨_,k,b,j,o,t,s,l⟩ := h.2 r i
  obtain ⟨a,u,p,v,q,y⟩ := (line_iff ..).mp j
  obtain ⟨_,key,payer,other,low,high,_⟩ := y
  have mem := Record.inTable (d:=d) a u
  obtain ⟨d1,c,_,_,paid,_⟩ := g.money _ mem
  have eq := key.symm.trans o
  have atMost := (GiftProposal.Partition.feasible_iff ..).mp
    (show Feasible _ _ _ _ (cap b m) from by cases m; exact high; exact low)
  refine ⟨t.symm.trans (payer.trans d1),s.symm.trans (other.trans c),k,
    p,v,q.trans eq,_,mem,eq,?_⟩
  rw [eq] at paid
  omega
end Dogma.Repeat.Crossed
