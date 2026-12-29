import Dogma.InterestWindow


set_option autoImplicit false
namespace Dogma.Overdue.Period

theorem priorDay (b : Bond) (xs : List (Item Delivery)) (p : Moment) (d : Nat)
    (h : p.day<d) :
    volume b p xs ≤ volume b ⟨d,0⟩ (xs.filter (fun e => decide (e.time.day<d))) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    by_cases x : e.time.day<d
    · have y : e.time.through ⟨d,0⟩=true := (Moment.through_iff ..).mpr (Or.inl x)
      simp only [List.filter,decide_eq_true x,if_true,volume,y,true_and]
      split <;> split <;> first | omega | simp_all
    · have y : e.time.through p≠true := by simp only [Ne,Moment.through_iff]; omega
      simpa [List.filter,x,volume,y] using ih

theorem insideBase (c : Case) (h : ready c=true) (d) (g : c.start.day≤d)
    (t : d≤c.throughDay) (v : Injury.Reading) (u) :
    (∃ n, 0<n ∧ principal v c u d=some n) ↔
    delivered c.book d<c.book.reason.debt.units ∧ shortened v c.book.limit d=false ∧ u d=.yes := by
  obtain ⟨_,s,_,_,_,_,a,p,m⟩ := (valid ..).mp h
  have j : d≤c.book.complete := by omega
  have positive : 0<Overlap.atStart c.book c.start := by unfold Overlap.atStart;omega
  constructor
  · rintro ⟨n,w,l⟩
    obtain ⟨x,xp,⟨_,_,_,_,_,q,r,b,i,e⟩,_⟩ := (balance _ _ _ _ _ w).mp l
    have y : delivered c.book d=b := (received_iff ..).mpr i
    exact ⟨by omega,q,r⟩
  rintro ⟨y,q,r⟩
  let x := openAmount c.book d
  have xp : 0<x := by dsimp only [x,openAmount];omega
  let n := if d=c.start.day then min x (Overlap.atStart c.book c.start) else x
  have np : 0<n := by dsimp only [n];split <;> omega
  exact ⟨n,np,(balance _ _ _ _ _ np).mpr ⟨x,xp,⟨_,s,p,j,g,q,r,_,(received_iff ..).mp rfl,rfl⟩,rfl⟩⟩

def last (l : Book) (p : Moment) :=
  delivered l p.day<l.reason.debt.units ∧ l.reason.debt.units≤volume l.reason.debt p l.payments

theorem noneLater (c : Case) (h : ready c=true) (p) (z : last c.book p)
    (d : Nat) (later : p.day<d) (inside : d≤c.throughDay) (v u) :
    principal v c u d=some 0 := by
  obtain ⟨_,s,_,_,_,_,a,l,_⟩ := (valid ..).mp h
  have k : d≤c.book.complete := by omega
  have m : c.book.reason.debt.units≤delivered c.book d :=
    Nat.le_trans z.2 (priorDay _ _ _ _ later)
  have zero : openAmount c.book d=0 := Nat.sub_eq_zero_of_le m
  simp only [principal,capital,s,bind,Option.bind, (Trace.ordered_iff ..).mpr l,
    decide_eq_true k,zero,beq_self_eq_true]
  simp

theorem finalDay (c : Case) (h : ready c=true) (p) (z : last c.book p)
    (a : c.start.day≤p.day) (b : p.day≤c.throughDay) (v u) :
    (∃ n, 0<n ∧ principal v c u p.day=some n) ↔
      shortened v c.book.limit p.day=false ∧ u p.day=.yes := by
  rw [insideBase c h _ a b v u,and_iff_right z.1]

theorem noIncrease (v c u d n) (p : principal v c u d=some n) (k : 0<n) :
    n≤openAmount c.book d := by
  obtain ⟨x,_,⟨_,_,_,_,_,_,_,q,r,g⟩,j⟩ := (balance _ _ _ _ _ k).mp p
  have e : delivered c.book d=q := (received_iff ..).mpr r
  unfold openAmount
  split at j <;> omega
end Dogma.Overdue.Period
