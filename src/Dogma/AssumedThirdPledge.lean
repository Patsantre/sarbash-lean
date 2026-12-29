import Dogma.AssumedShield


set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup
open Obligations.DebtAssumption
open Defence (Time)
inductive PledgeLaw where | permission | bilateral deriving DecidableEq

def concerns (v : PledgeLaw) (b : Security) (h : Time) (p : Grant) :=
  p.security==b.id && p.transfer==b.ref && p.provider==b.provider &&
  p.creditor==b.ref.creditor && p.debtors.any (fun ds => decide (b.ref.incoming∈ds)) &&
  !h.before p.effective && (v==.permission || p.agreedWithCreditor)

def Concerns (v : PledgeLaw) (b : Security) (h : Time) (p : Grant) :=
  p.security=b.id ∧ p.transfer=b.ref ∧ p.provider=b.provider ∧
  p.creditor=b.ref.creditor ∧ (∃ ds,p.debtors=some ds ∧ b.ref.incoming∈ds) ∧
  h.before p.effective=false ∧ (v=.permission ∨ p.agreedWithCreditor=true)

theorem matchGrant (v b h p) : concerns v b h p=true ↔ Concerns v b h p := by
  cases a : p.debtors <;> simp [concerns,Concerns,a,Option.any,and_assoc]

def pages (v : PledgeLaw) (x : File) (q : Point) :=
  x.security.permissions.filter (concerns v x.security q.changed)

def ascertain (v x q) :=
  let ps := pages v x q
  if ps.any (fun p => !(through x).before p.known) then some true
  else if ps.isEmpty then some false else none

def PermissionFor (v : PledgeLaw) (x : File) (q : Point) (p : Grant) :=
  p ∈ x.security.permissions ∧ Concerns v x.security q.changed p

theorem evidence (v x q) :
    (ascertain v x q=some true ↔
        ∃ p, PermissionFor v x q p ∧ (through x).before p.known=false) ∧
    (ascertain v x q=some false ↔ ¬∃ p,PermissionFor v x q p) := by
  have a : (pages v x q).any (fun p => !(through x).before p.known)=true ↔
      ∃ p,PermissionFor v x q p ∧ (through x).before p.known=false := by
    simp [pages,PermissionFor,matchGrant,List.any_eq_true,List.mem_filter]
  have b : (∃ p,PermissionFor v x q p) ↔ ∃ p,p∈pages v x q := by
    simp [pages,PermissionFor,matchGrant,List.mem_filter]
  rw [←a,b]
  unfold ascertain
  cases pages v x q with
  | nil => simp [List.isEmpty]
  | cons p l =>
    have k : ∃ y,y∈p::l := ⟨p,by simp⟩
    rw [iff_true_intro k]
    dsimp only
    cases (p::l).any (fun p => !(through x).before p.known) <;> simp [List.isEmpty]

def dated (v x q) := (pages v x q).all fun p => !p.known.before p.effective
def pledge (v : PledgeLaw) (x : File) : Option Answer := do
  let q ← point x
  guard (x.security.instrument.method==.pledge && dated v x q)
  return result .byPerson q (ascertain v x q)

theorem reviewed (v x a) : pledge v x=some a ↔
    ∃ q,Valid x q ∧ x.security.instrument.method=.pledge ∧
      (∀ p,PermissionFor v x q p → p.known.before p.effective=false) ∧
      result .byPerson q (ascertain v x q)=a := by
  have e (q) : dated v x q=true ↔
      ∀ p,PermissionFor v x q p → p.known.before p.effective=false := by
    simp [dated,pages,List.all_eq_true,List.mem_filter,PermissionFor,matchGrant]
  simp only [←extract,←e]
  cases g : point x <;> simp [pledge,guard,g,and_assoc]

theorem supported (v x) :
    (∃ a,pledge v x=some a ∧ a.incoming=some true) ↔
    ∃ q,Valid x q ∧ x.security.instrument.method=.pledge ∧
      (∀ p,PermissionFor v x q p → p.known.before p.effective=false) ∧
      ∃ p,PermissionFor v x q p ∧ (through x).before p.known=false := by
  simp only [reviewed,←(evidence ..).1]
  constructor
  · rintro ⟨_,⟨q,j,u,g,rfl⟩,p⟩
    exact ⟨q,j,u,g,p⟩
  rintro ⟨q,j,u,g,p⟩
  exact ⟨_,⟨q,j,u,g,rfl⟩,p⟩
end Dogma.Assumption.Protection.Backup
