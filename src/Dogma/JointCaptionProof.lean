import Dogma.JointCaption

set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal.Caption
open Tape
open Obligations.Surety (Component)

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
  rw [breakdown ((evaluate_iff ..).mp h).1.rows,← (accounts h).1.ledger,← (accounts h).2.ledger]
  simp only [Parts.total,credited,extra];omega

theorem ceiling {f t es z} (h : evaluate f t es=some z) :
    (credited f.columns z .debtor).total+(credited f.columns z .surety).total+(left z).total=f.columns.due.total ∧
    (∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+(credited f.columns z .surety).total≤n) := by
  have a := (accounts h).1.shared
  have b := (accounts h).2.shared
  have c := ((evaluate_iff ..).mp h).1.opening.funds
  simp only [credited,left,Parts.total,File.due] at *
  exact ⟨by omega,fun n e => by have := c n e;omega⟩

theorem exhausted {f t es z} (h : evaluate f t es=some z) :
    (left z).total=0 ↔ Satisfied f.columns (lines (seen t es)) := by
  have a := (accounts h).1.rest
  have b := (accounts h).2.rest
  simp only [left,Parts.total,Satisfied];omega

theorem writ_iff {f} (a : Opening f) (s x) :
    DemandOn (title f.columns s) (writ f.columns s x) x ↔ 0<x.total := by
  simp [DemandOn,writ,((titles f a).2.2.2.2 s).1]
  exact fun _ => rfl

theorem choose {f t es z} (h : evaluate f t es=some z) (s x) :
    May f.columns z s x ↔ 0<x.total ∧ Fits z x := by
  have a := covered h
  constructor
  · rintro ⟨d,w,⟨_,_,_,_,q,pos⟩,r⟩
    exact ⟨q ▸ pos,((single a ..).mp r).1⟩
  rintro ⟨pos,r⟩
  exact ⟨_,z,(writ_iff ((evaluate_iff ..).mp h).1.opening s x).mpr pos,
    (single a ..).mpr ⟨r,rfl⟩⟩

theorem jointChoice {f t es z} (h : evaluate f t es=some z) (x y w) :
    (∃ d p, DemandOn (title f.columns .debtor) d x ∧ DemandOn (title f.columns .surety) p y ∧
      move z (.both d x p y)=some w) ↔ May f.columns z .debtor x ∧ May f.columns z .surety y ∧ w=z := by
  have a := covered h
  have op := ((evaluate_iff ..).mp h).1.opening
  rw [choose h,choose h]
  constructor
  · rintro ⟨d,p,⟨_,_,_,_,q,i⟩,⟨_,_,_,_,r,j⟩,u⟩
    obtain ⟨m,n,v⟩ := (together a ..).mp u
    exact ⟨⟨q ▸ i,m⟩,⟨r ▸ j,n⟩,v⟩
  rintro ⟨⟨i,m⟩,⟨j,n⟩,v⟩
  exact ⟨_,_,(writ_iff op _ _).mpr i,(writ_iff op _ _).mpr j,(together a ..).mpr ⟨m,n,v⟩⟩

theorem noMore {f t es z} (h : evaluate f t es=some z) (s) :
    (¬ ∃ x, May f.columns z s x) ↔ Satisfied f.columns (lines (seen t es)) := by
  rw [← exhausted h]
  simp only [choose h,Fits,Parts.total]
  constructor
  · intro a
    apply Classical.byContradiction
    intro pos
    exact a ⟨left z,by omega,Nat.le_refl _,Nat.le_refl _⟩
  rintro e ⟨x,v⟩;omega



theorem bothWays {f t es z} (h : evaluate f t es=some z) (d x p y w) :
    (move z (.both d x p y)=some w ↔
      ∃ u, move z (.ask .debtor d x)=some u ∧ move u (.ask .surety p y)=some w) ∧
    (move z (.both d x p y)=some w ↔
      ∃ u, move z (.ask .surety p y)=some u ∧ move u (.ask .debtor d x)=some w) :=
  orders (covered h) d x p y w

def named (c : Component) (es : List Row) := es.map fun e => Named.mk c e
def standard (f : Case) : File := ⟨f.cover,f.packet,.interest,f.interest,f.special⟩

theorem interest (f t es) :
    evaluate (standard f) t (named .interest es) = JointPrincipal.evaluate f t es := by
  have mem (xs) : lines (seen t (named .interest xs)) = visible t xs ∧
      (seen t (named .interest xs)).all (fun q => q.second == Component.interest) = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons e xs ih =>
      cases b : e.time.through t <;>
        simp [lines,seen,visible,named,b] at ih ⊢ <;> exact ih
  have same : ready (standard f) = JointPrincipal.ready f := rfl
  have equal : (standard f).columns = f := rfl
  simp only [evaluate,JointPrincipal.evaluate,audit,JointPrincipal.audit,(mem es).1,equal,same]
  change (if (_ && (seen t (named .interest es)).all (fun q => q.second == Component.interest))
    then _ else _) = _
  rw [(mem es).2,Bool.and_true]
  rfl

end Dogma.Personal.Routes.JointPrincipal.Caption
