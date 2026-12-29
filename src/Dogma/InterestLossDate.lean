import Dogma.InterestRecord
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later


def current (c : Case) := {c with throughDay:=c.asOf.day}
def examine (c u f y w p d) := check (current c) u f y w p d

theorem independent (c u f y w p d) (k) :
    examine {c with throughDay:=k} u f y w p d=examine c u f y w p d := rfl

theorem readyNow (c : Case) (a : ready c=true) (k : c.asOf.day≤c.book.complete) :
    ready (current c)=true := by
  obtain ⟨h,i,j,s,t,b,_,m,n⟩ := (valid ..).mp a
  exact (valid ..).mpr ⟨h,i,j,s,Nat.le_trans t b,Nat.le_refl _,k,m,n⟩

theorem beyond (c u d) (a : ready c=true) (y : d≤c.book.complete)
    (off : shortened .quotation c.book.limit d=true ∨ openAmount c.book d=0) :
    principal .quotation c u d=some 0 := by
  obtain ⟨_,j,_,_,_,_,_,q,_⟩ := (valid ..).mp a
  have ord := (Trace.ordered_iff ..).mpr q
  rcases off with k|k <;>
    simp [principal,capital,active,j,ord,k,y]

theorem zeroDays (p r : Interest.Schedule) (d n : Nat)
    (z : ∀ i, d≤i → i<d+n → p i=some 0) :
    Interest.accrue p r d n=some 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    have stop : Interest.dayCharge p r d=some 0 := by
      simp [Interest.dayCharge,z d (by omega) (by omega)]
    rw [Interest.accrue,stop,ih (d+1) (fun i a b => z i (by omega) (by omega))]
    rfl

theorem unchanged (p r : Interest.Schedule) (d n m : Nat) (le : n≤m)
    (z : ∀ i, d+n≤i → i<d+m → p i=some 0) :
    Interest.accrue p r d m=Interest.accrue p r d n := by
  induction n generalizing d m with
  | zero => exact zeroDays _ _ _ _ z
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Interest.accrue,Interest.accrue,
        ih (d+1) m (by omega) (fun i l k => z i (by omega) (by omega))]

def Quiet (c : Case) :=
  ∀ d, c.throughDay<d → d≤c.asOf.day →
    shortened .quotation c.book.limit d=true ∨ openAmount c.book d=0

theorem limit (c : Case) (l : Limit) (h : c.book.limit=some l)
    (a : l.lastDay≤c.throughDay) : Quiet c := by
  intro d p _
  exact Or.inl (by simp [shortened,h,Option.any,show l.lastDay<d from Nat.lt_of_le_of_lt a p])

theorem sameBill (c u f y w) (a : ready c=true) (k : c.asOf.day≤c.book.complete)
    (off : Quiet c) :
    bill .quotation (current c) u f y w=bill .quotation c u f y w := by
  obtain ⟨_,_,_,_,start,b,_,_,_⟩ := (valid ..).mp a
  have n : count (current c)=c.asOf.day+1-c.start.day := rfl
  have m : count c=c.throughDay+1-c.start.day := rfl
  have le : count c≤count (current c) := by omega
  have cost (r) := unchanged (principal .quotation c u) r c.start.day _ _ le
    (fun d z g => beyond _ _ _ a (by omega) (off d (by omega) (by omega)))
  rw [bill,bill,if_pos a,if_pos (readyNow _ a k)]
  change price (principal .quotation c u) _ c.start.day (count (current c)) _ _=_
  unfold price
  rw [cost]
  rfl
end Dogma.Overdue.Period.Damage.Entitlement.Record.Later
