import Dogma.TrancheSource
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Life Life.Ledger Revision Integrated Common

inductive AllocationStatus where
  | noFinal
  | exceeds (byUnits : Nat)
  | fits (free : Nat)
  deriving Repr, DecidableEq

structure Example where
  earlier : List Portion
  last : Portion
  securedMoney : Nat
  state : AllocationStatus
  deriving Repr, DecidableEq

def checkMoney (k s q : Nat) :=
  if k=0 then AllocationStatus.noFinal
  else if s<q then .exceeds (q-s) else .fits (s-q)

def byOrder (t : Table) (o : Order) : Example :=
  let y := atFinal o t.maximum t.finalCash t.rows
  let p := portion o t.rows (start t.maximum t.finalCash t.rows)
  ⟨p,(y.secured,t.lastID),y.cash+y.secured,checkMoney y.secured (y.cash+y.secured) t.repeated⟩

def model (t : Table) (s k : Nat) : Example :=
  ⟨fill t.rows (s-k) (t.maximum-s),(k,t.lastID),s,checkMoney k s t.repeated⟩

def Calculated (t : Table) (x : Example) :=
  x.last.2=t.lastID ∧
    Allocation t.maximum t.finalCash t.rows x.securedMoney x.last.1 x.earlier ∧
    x.state=checkMoney x.last.1 x.securedMoney t.repeated

def witness (t : Table) (s k : Nat) :=
  if lower t.total≤s ∧ s≤upper t.total ∧ least t.total s≤k ∧ k≤most t.total s then
    some (model t s k)
  else none

theorem model_iff (t s k x) :
    witness t s k=some x ↔ Assigned t.total s k ∧ x=model t s k := by
  unfold witness
  rw [exact_iff];split <;> rename_i h
  · rw [Option.some.injEq]; exact ⟨fun e => ⟨h,e.symm⟩,fun e => e.2.symm⟩
  · simp [h]

theorem witness_iff (t s k) :
    (∃ x, witness t s k=some x) ↔ (∃ xs, Allocation t.maximum t.finalCash t.rows s k xs) := by
  rw [rows_iff]
  simp only [model_iff,exists_and_right]
  simp [Table.total]

theorem explains (t s k x) (h : witness t s k=some x) :
    Calculated t x ∧ x.securedMoney=s ∧ x.last.1=k := by
  obtain ⟨k,rfl⟩ := (model_iff ..).mp h
  exact ⟨⟨rfl,sample _ _ _ _ _ k,rfl⟩,rfl,rfl⟩

theorem checkOrder (t : Table) (o) (h : Valid t.total) :
    Calculated t (byOrder t o) ↔ (byOrder t o).state≠.noFinal := by
  have law := (ordered o t.maximum t.finalCash t.rows h).2
  simp only [Calculated,byOrder,true_and,and_true,law]
  unfold checkMoney
  split
  · simp_all
  · split <;> simp <;> omega

def low (t : Table) := model t (lower t.total) (least t.total (lower t.total))
def high (t : Table) := model t (upper t.total) (most t.total (upper t.total))
def status (t : Table) := verdict t.total t.repeated

theorem endpoints (t : Table) (h : Valid t.total) :
    Calculated t (low t) ∧ Calculated t (high t) := by
  obtain ⟨a,b⟩ := limits _ h
  exact ⟨(explains _ _ _ _ ((model_iff ..).mpr ⟨a,rfl⟩)).1,
    (explains _ _ _ _ ((model_iff ..).mpr ⟨b,rfl⟩)).1⟩

theorem room_iff (t x n) (h : Calculated t x) :
    x.state=.fits n ↔ t.repeated+n=x.securedMoney := by
  obtain ⟨_,⟨_,_,_,p,_⟩,e⟩ := h
  rw [e,checkMoney,if_neg (Nat.ne_of_gt p)]
  split <;> simp <;> omega

theorem uncertain (t) :
    status t=.someOnly ↔
      (∃ x, Calculated t x ∧ x.securedMoney<t.repeated) ∧
      (∃ x n, Calculated t x ∧ x.state=.fits n) := by
  rw [status,mixed]
  constructor
  · rintro ⟨⟨s,k,a,u⟩,⟨p,q,b,v⟩⟩
    obtain ⟨x,j,_⟩ := explains _ _ _ _ ((model_iff ..).mpr ⟨a,rfl⟩)
    obtain ⟨y,g,_⟩ := explains _ _ _ _ ((model_iff ..).mpr ⟨b,rfl⟩)
    exact ⟨⟨_,x,by omega⟩,_,p-t.repeated,y,(room_iff _ _ _ y).mpr (by omega)⟩
  · rintro ⟨⟨x,a,u⟩,⟨y,n,b,v⟩⟩
    have r := (room_iff _ _ _ b).mp v
    exact ⟨⟨_,_,(rows_iff ..).mp ⟨_,a.2.1⟩,u⟩,_,_,(rows_iff ..).mp ⟨_,b.2.1⟩,by omega⟩
end Dogma.Repeat.Slice
