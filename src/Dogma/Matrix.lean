import Dogma.FarmCases
import Dogma.CompetingCreditors




set_option autoImplicit false
namespace Dogma.Plural.Matrix

structure Totals where
  d1 : Nat
  d2 : Nat
  c1 : Nat
  c2 : Nat
  deriving Repr, DecidableEq

structure Grid where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

def Grid.total (g : Grid) := g.a + g.b + g.c + g.d
def Grid.rows (g : Grid) := [g.a,g.b,g.c,g.d,g.total]

def possible (t : Totals) (p r : Grid) :=
  r.a+r.b+p.a+p.b == t.d1 && r.c+r.d+p.c+p.d == t.d2 &&
    r.a+r.c+p.a+p.c == t.c1 && r.b+r.d+p.b+p.d == t.c2

def Licensed (t : Totals) (p r : Grid) :=
  r.a+r.b+p.a+p.b = t.d1 ∧ r.c+r.d+p.c+p.d = t.d2 ∧
    r.a+r.c+p.a+p.c = t.c1 ∧ r.b+r.d+p.b+p.d = t.c2

theorem licensed_iff (t : Totals) (p r : Grid) :
    possible t p r = true ↔ Licensed t p r := by simp [possible,Licensed,and_assoc]

def complete (t : Totals) (p : Grid) (a : Nat) :=
  let b := t.d1-p.a-p.b-a
  let c := t.c1-p.a-p.c-a
  Grid.mk a b c (t.d2-p.c-p.d-c)

def grids (t : Totals) (p : Grid) :=
  ((throughZero (min t.d1 t.c1)).map (complete t p)).filter (possible t p)

theorem grid_iff (t : Totals) (p r : Grid) :
    r ∈ grids t p ↔ Licensed t p r := by
  simp only [grids,List.mem_filter,List.mem_map,throughZero_iff,licensed_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨r.a,?_,?_⟩,h⟩
    · unfold Licensed at h; omega
    · cases r
      unfold Licensed at h
      simp [complete] at *
      omega

theorem same_total (t : Totals) (p r : Grid) (h : r ∈ grids t p) :
    r.total+p.total = t.d1+t.d2 ∧ r.total+p.total = t.c1+t.c2 := by
  have k := (grid_iff _ _ _).mp h
  unfold Licensed at k
  unfold Grid.total
  omega

theorem unique_row (t : Totals) (p r u : Grid) (h : r ∈ grids t p)
    (w : u ∈ grids t p) (s : r.a = u.a) : r = u := by
  obtain ⟨⟨x,_,rfl⟩,_⟩ := (show (∃ x, x ∈ throughZero (min t.d1 t.c1) ∧ complete t p x = r) ∧
    possible t p r = true from by simpa only [grids,List.mem_filter,List.mem_map] using h)
  obtain ⟨⟨y,_,rfl⟩,_⟩ := (show (∃ y, y ∈ throughZero (min t.d1 t.c1) ∧ complete t p y = u) ∧
    possible t p u = true from by simpa only [grids,List.mem_filter,List.mem_map] using w)
  exact congrArg (complete t p) s

def totals : Totals := ⟨3,2,2,3⟩
def paid (x y : Nat) : Grid := ⟨x,0,0,y⟩
def archive (x y : Nat) := (grids totals (paid x y)).map Grid.rows

theorem reconstruct (x y : Nat) (r : List Nat) :
    r ∈ archive x y ↔ ∃ a b c d s, r = [a,b,c,d,s] ∧ a+b+x = 3 ∧ c+d+y = 2 ∧
      a+c+x = 2 ∧ b+d+y = 3 ∧ s = a+b+c+d := by
  simp only [archive,List.mem_map,grid_iff]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,w,rfl⟩
    simp [Licensed,totals,paid] at w
    exact ⟨a,b,c,d,a+b+c+d,rfl,w.1,by omega,w.2.2.1,by omega,rfl⟩
  · rintro ⟨a,b,c,d,u,rfl,p,q,j,_k,rfl⟩
    exact ⟨⟨a,b,c,d⟩,by simp [Licensed,totals,paid];omega,rfl⟩

def because (n x y : Nat) : List Grid := (grids totals (paid x y)).filter (fun r => r.b == n)
theorem refine_iff (n x y : Nat) (r : Grid) :
    r ∈ because n x y ↔ Licensed totals (paid x y) r ∧ r.b = n := by
  simp [because,List.mem_filter,grid_iff]

theorem indivisible_answers :
    archive 0 0 = [[2,1,0,2,5],[1,2,1,1,5],[0,3,2,0,5]] ∧
    archive 1 1 = [[1,1,0,1,3],[0,2,1,0,3]] ∧ archive 1 2 = [[1,1,0,0,2]] ∧
    because 2 1 1 = [⟨0,2,1,0⟩] ∧ because 3 1 1 = [] ∧
    [1,2,0,0,3] ∉ archive 1 1 ∧ archive 3 0 = [] := by decide

end Dogma.Plural.Matrix
