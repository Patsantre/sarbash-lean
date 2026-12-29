import Dogma.TwoDenials
import Dogma.ReceiptCopiesLaw





set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past
open Receipt Later Redress Redress.Cooperate ByPosition

inductive Sequence where
  | sheetFirst
  | denialFirst
  deriving Repr, DecidableEq

def prior (w : Sequence) (s d : Moment) :=
  match w with
  | .sheetFirst => s.through d
  | .denialFirst => s.earlier d

def disclosed (w : Sequence) (a : Ledger) (b : Bond) (e : Entry) (t : Moment) :=
  (eligibleSheets a b).any fun s =>
    prior w s.time t && s.lines.any (matchesRow a.file b s · e)

def Shown (w : Sequence) (a : Ledger) (b : Bond) (e : Entry) (t : Moment) :=
  ∃ s ∈ a.sheets, Exact a b s ∧ prior w s.time t=true ∧
    ∃ l ∈ s.lines, Matches a.file b s l e

theorem disclosed_iff (w a b e t) :
    disclosed w a b e t=true ↔ Shown w a b e t := by
  simp only [disclosed,Shown,eligibleSheets,List.any_eq_true,List.mem_filter,
    fits_iff,matches_iff,Bool.and_eq_true,and_assoc]

theorem durable {w a b e t} (h : Shown w a b e t) : Certified a b e := by
  obtain ⟨s,m,i,_,l⟩ := h
  exact ⟨s,m,i,l⟩

theorem collision {a b e t}
    (y : Shown .sheetFirst a b e t) (n : ¬Shown .denialFirst a b e t) :
    ∃ s ∈ a.sheets, Exact a b s ∧ s.time=t ∧ ∃ l ∈ s.lines, Matches a.file b s l e := by
  obtain ⟨s,m,i,k,l⟩ := y
  have z : s.time.earlier t ≠ true := fun p => n ⟨s,m,i,p,l⟩
  simp [prior,Moment.through,z] at k
  exact ⟨s,m,i,k,l⟩

def openRow (w : Sequence) (v : When) (a : Ledger) (x : Book) (p : Protest)
    (e : Entry) (r : Report) : Bool :=
  let s := Series.context a.file e r
  identifies a.file x.base e.paid.time e.papers p && addressed s p.denial.address &&
    hadGround v s r p.denial &&
    !(r.seen.signed && r.atReply.any (fun q => prior w q p.denial.address.whenAt)) &&
    !disclosed w a x.base e p.denial.address.whenAt

def Unsatisfied (w : Sequence) (v : When) (a : Ledger) (x : Book) (p : Protest)
    (e : Entry) (r : Report) :=
  Identifies a.file x.base e.paid.time e.papers p ∧
  Directed (Series.context a.file e r) p.denial.address ∧
  Ground v (Series.context a.file e r) r p.denial ∧
  ¬(r.seen.signed=true ∧ ∃ q, r.atReply=some q ∧ prior w q p.denial.address.whenAt=true) ∧
  ¬Shown w a x.base e p.denial.address.whenAt

theorem open_iff (w v a x p e r) :
    openRow w v a x p e r=true ↔ Unsatisfied w v a x p e r := by
  have bz (z : Bool) : (!z)=true ↔ ¬z=true := by cases z <;> decide
  have opt (f : Moment → Bool) (o : Option Moment) :
      o.any f=true ↔ ∃ q, o=some q ∧ f q=true := by cases o <;> simp [Option.any]
  simp only [openRow,Unsatisfied,Bool.and_eq_true,bz,opt,identifies_iff,
    addressed_iff,ground_iff,disclosed_iff,and_assoc]



def standingAt (w : Sequence) (v : When) (a : Ledger) (x : Book) (p : Protest) :=
  p.denial.act==.issue &&
    p.lifted.all (p.denial.address.whenAt.through ·) &&
    (a.entries.zip x.reports).any fun z => openRow w v a x p z.1 z.2

def LiveAt (w : Sequence) (v : When) (a : Ledger) (x : Book) (p : Protest) :=
  p.denial.act=.issue ∧
  (∀ s, p.lifted=some s → p.denial.address.whenAt.through s=true) ∧
  ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧ Unsatisfied w v a x p e r

theorem standing_iff (w v a x p) :
    standingAt w v a x p=true ↔ LiveAt w v a x p := by
  have opt (f : Moment → Bool) (o : Option Moment) :
      o.all f=true ↔ ∀ t, o=some t → f t=true := by cases o <;> simp [Option.all]
  simp only [standingAt,LiveAt,Bool.and_eq_true,beq_iff_eq,opt,List.any_eq_true,
    open_iff,and_assoc]
  constructor
  · rintro ⟨g,h,⟨e,r⟩,k,u⟩; exact ⟨g,h,e,r,k,u⟩
  rintro ⟨g,h,e,r,k,u⟩; exact ⟨g,h,(e,r),k,u⟩

theorem allServed {w v a x p}
    (done : ∀ e r, (e,r) ∈ a.entries.zip x.reports →
      Directed (Series.context a.file e r) p.denial.address →
      Shown w a x.base e p.denial.address.whenAt) :
    standingAt w v a x p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,e,r,m,_,d,_,_,s⟩ := (standing_iff ..).mp h
  exact s (done e r m d)

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past
