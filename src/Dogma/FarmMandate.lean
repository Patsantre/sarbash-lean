import Dogma.FarmReceipts
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Plural.Farm

theorem names (v c) (a : Agreement) (xs : Table) (agent e)
    (hk : Many.Distinct (a.contents.map Prod.fst))
    (hn : Many.Distinct (xs.map Prod.fst)) (rows : ∀ x, x ∈ a.contents ↔ x ∈ xs) :
    statement v c (some a) agent e=statement v c (some {a with contents:=xs}) agent e := by
  unfold statement
  rw [sameDues v tractor .holders a 21 xs hk hn rows,sameDues v tractor .holders a 20 xs hk hn rows]

theorem linked (v) (a : Agreement) :
    Choice.shares (Choice.one v tractor .holders a) =
      allocation tractor .holders (terms v tractor .holders (some a)) := by
  cases h : counts v tractor .holders a
  · simp [Choice.one,h,Choice.shares,terms]
  cases m : Named.arrange (tractor.side .holders).ids a.contents with
  | none =>
    simp [Choice.one,h,Choice.byPerson,m,Choice.shares,terms]
    rfl
  | some ys =>
    cases b : divided tractor .holders ys <;>
      simp [Choice.one,h,Choice.byPerson,m,Choice.shares,terms,allocation,b]

namespace Mandate
abbrev Letter := Option Deposit.Agent
abbrev Cash := Item Delivery

structure Left where
  father : Nat
  son : Nat
  deriving Repr, DecidableEq

structure Use where
  cash : Cash
  forFather : Nat
  forSon : Nat
  extra : Nat
  deriving Repr, DecidableEq

def capFather (a : Letter) (d : Left) (e : Cash) :=
  if e.what.recipient=20 ∨ (e.what.recipient=21 ∧ canReceive e.time a=true)
  then d.father else 0
def capSon (d : Left) (e : Cash) := if e.what.recipient=21 then d.son else 0
def used (a : Letter) (d : Left) (e : Cash) :=
  min e.what.units (capFather a d e + capSon d e)

def Applied (a : Letter) (d : Left) (e : Cash) (r : Use) :=
  r.cash=e ∧ r.forFather≤capFather a d e ∧ r.forSon≤capSon d e ∧
  r.forFather+r.forSon=used a d e ∧ r.forFather+r.forSon+r.extra=e.what.units

def limits : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: limits n

theorem upto (n x) : x ∈ limits n ↔ x ≤ n := by
  induction n with
  | zero => simp [limits]
  | succ n ih => simp [limits,ih];omega



def options (a : Letter) (d : Left) (e : Cash) :=
  let n := used a d e
  ((limits (min (capFather a d e) n)).filter (fun x =>
    decide (n-x≤capSon d e))).map (fun x => Use.mk e x (n-x) (e.what.units-n))

theorem options_iff (a d e r) : r ∈ options a d e ↔ Applied a d e r := by
  have m : used a d e≤e.what.units := Nat.min_le_left ..
  simp only [options,List.mem_map,List.mem_filter,upto,decide_eq_true_eq,Applied]
  constructor
  · rintro ⟨x,⟨k,u⟩,rfl⟩
    simp only
    exact ⟨trivial,by omega,u,by omega,by omega⟩
  obtain ⟨f,x,y,w⟩ := r
  simp only
  rintro ⟨rfl,h,j,p,q⟩
  exact ⟨x,⟨by omega,by omega⟩,by simp <;> omega⟩

theorem possible (a d e) : ∃ r, r ∈ options a d e := by
  rw [show (∃ r, r ∈ options a d e) ↔ ∃ r, Applied a d e r from exists_congr (options_iff a d e)]
  let x := min (capFather a d e) (used a d e)
  refine ⟨⟨e,x,used a d e-x,e.what.units-used a d e⟩,rfl,?_,?_,?_,?_⟩ <;>
    simp only [x,used] <;> omega

def reduce (d : Left) (r : Use) :=
  Left.mk (d.father-r.forFather) (d.son-r.forSon)

theorem balanced (a d e r) (h : Applied a d e r) :
    (reduce d r).father+r.forFather=d.father ∧
    (reduce d r).son+r.forSon=d.son ∧
    r.forFather+r.forSon+r.extra=e.what.units ∧
    (e.what.recipient=21 → 0<r.forFather → canReceive e.time a=true) := by
  obtain ⟨_,p,q,_,k⟩ := h
  unfold capFather at p
  unfold capSon at q
  simp only [reduce]
  split at p <;> split at q <;> simp_all <;> omega
end Mandate
end Dogma.Plural.Farm
