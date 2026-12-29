import Dogma.Quality



set_option autoImplicit false
namespace Dogma.Quality.Returns
abbrev Entry := Item Delivery
def here (x : Entry) (xs : List Entry) (t : Moment) := Trace.snapshot xs x.deal t

def logOK (x y : Entry) (xs : List Entry) (t : Moment) :=
  let ys := here x xs t
  x.deal==y.deal && x.what.giver==y.what.recipient && x.what.recipient==y.what.giver &&
    x.what.giver != x.what.recipient && decide (0<x.what.units ∧ 0<y.what.units) &&
    y.time.through t && Trace.ordered (x::y::ys) &&
    ys.all (fun e => (inverse x).direct e || (inverse y).direct e)

def Log (x y : Entry) (xs : List Entry) (t : Moment) :=
  x.deal=y.deal ∧ x.what.giver=y.what.recipient ∧ x.what.recipient=y.what.giver ∧
    x.what.giver≠x.what.recipient ∧ 0<x.what.units ∧ 0<y.what.units ∧
    y.time.through t=true ∧ Trace.Admissible (x::y::here x xs t) ∧
    ∀ e ∈ here x xs t, Qualifies (inverse x) e ∨ Qualifies (inverse y) e

theorem usable (x y xs t) : logOK x y xs t=true ↔ Log x y xs t := by
  simp [logOK,Log,List.all_eq_true,Trace.ordered_iff,direct_iff,and_assoc]

theorem disjoint (x y xs t) (ok : Log x y xs t) (e : Entry) :
    ¬(Qualifies (inverse x) e ∧ Qualifies (inverse y) e) := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := ok
  have u : x.uid≠y.uid := by
    cases h with
    | cons _ _ _ other => exact (other y (List.mem_cons_self ..)).1
  rintro ⟨a,b⟩
  exact u (a.2.1.symm.trans b.2.1)

def compute (x y : Entry) (xs : List Entry) (t : Moment) :=
  let ys := here x xs t
  if logOK x y xs t then some (balance (inverse x) t ys,balance (inverse y) t ys) else none

theorem accounts (x y xs t a b) : compute x y xs t=some (a,b) ↔
    Log x y xs t ∧
    (∃ n, Received (inverse x) t (here x xs t) n ∧ Balances x.what.units n a) ∧
    (∃ n, Received (inverse y) t (here x xs t) n ∧ Balances y.what.units n b) := by
  have eqn (k : Entry) (z : Account) :
      balance (inverse k) t (here x xs t)=z ↔
      ∃ n, Received (inverse k) t (here x xs t) n ∧ Balances k.what.units n z :=
    balance_iff ..
  simp only [compute,←usable,←eqn]
  cases logOK x y xs t <;> simp

def even (a : Account) := a.openAmount==0 && a.extra==0

def restored (x y xs t) :=
  (compute x y xs t).map fun z => even z.1 && even z.2

theorem exact (x y xs t) : restored x y xs t=some true ↔
    Log x y xs t ∧ Received (inverse x) t (here x xs t) x.what.units ∧
    Received (inverse y) t (here x xs t) y.what.units := by
  have z (k : Entry) : even (balance (inverse k) t (here x xs t))=true ↔
      Received (inverse k) t (here x xs t) k.what.units := by
    rw [←received_iff]
    simp only [balance,settle,even,inverse,Bool.and_eq_true,beq_iff_eq]
    omega
  rw [←usable]
  cases h : logOK x y xs t <;> simp [restored,compute,h,z]

def reversePay (i k n : Nat) : Entry := {y2 with uid:=i,time:=⟨6,k⟩,what:={y2.what with units:=n}}
def again := reversePay 14 3 15
def answer (xs : List Entry) (pos := 3) := restored x1 x2 xs ⟨6,pos⟩
theorem net :
    paired x1 x2 [y1,y2,again]=true ∧
    answer [y1,y2,again] 2=some true ∧ answer [y1,y2,again]=some false ∧
    compute x1 x2 [y1,y2,again] ⟨6,3⟩=some (⟨50,0,0⟩,⟨15,0,15⟩) ∧
    answer [y1,reversePay 13 2 14]=some false ∧
    answer [y1,reversePay 13 2 6,reversePay 14 3 9]=some true ∧
    answer [y1,reversePay 13 2 6,reversePay 13 3 9]=none ∧
    answer [y1,y2,{again with deal:=4}]=some true ∧
    answer [y1,y2,{again with what:={again.what with forKey:=90}}]=none ∧
    answer [y1,y2,{again with time:=⟨6,4⟩}]=some true := by decide
end Dogma.Quality.Returns
