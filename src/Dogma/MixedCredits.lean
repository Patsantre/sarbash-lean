import Dogma.MixedDecision


set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Money
abbrev Payments := List (Item Delivery)
def debt (x : Hearing) := newDuty x.file.breach x.loss
def visible (t : Moment) (ys : Payments) := ys.filter (fun e => e.time.through t)
def good (x : Hearing) (t : Moment) (ys : Payments) :=
  x.hearing.through t && Trace.ordered (visible t ys) &&
    (visible t ys).all (fun e => !(debt x).direct e || x.loss.atTime.earlier e.time)
def Admissible (x : Hearing) (t : Moment) (ys : Payments) :=
  x.hearing.through t=true ∧ Trace.Admissible (visible t ys) ∧
    ∀ e∈ys,e.time.through t=true → Qualifies (debt x) e → x.loss.atTime.earlier e.time=true

theorem calendar (x t ys) : good x t ys=true ↔ Admissible x t ys := by
  simp only [good,Admissible,Trace.ordered_iff,Bool.and_eq_true,List.all_eq_true,and_assoc]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply forall_congr';intro e
  rw [←direct_iff]
  cases a : (debt x).direct e <;> simp [a,visible,List.mem_filter]

def ledger (x : Hearing) (t : Moment) (ys : Payments) := volume (debt x) t (visible t ys)
theorem movement (x t ys) : ledger x t ys=volume (debt x) t ys := by
  unfold ledger visible
  induction ys with
  | nil => rfl
  | cons e es ih =>
    cases v : e.time.through t <;> simp [List.filter,v,volume,ih]

def amount (x : Hearing) (c : Cut) (paid : Nat) :=
  account x.loss.units c.prior (remainder x.loss.units c) paid

def collect (v : Policy) (x : Hearing) (l : Limits) (c : Cut) (t : Moment) (ys : Payments) :=
  if good x t ys then
    (verdict v x l c).map (fun y => (y.1,y.2,amount x c (ledger x t ys)))
  else []

theorem record (v x l c t ys e q z) : (e,q,z)∈collect v x l c t ys ↔
    Admissible x t ys ∧ Witness x e ∧ powers v (byRisk x) x.assessment.facts e=q ∧
    DivisionOf q l x.loss.units c ∧ ∃ n, Received (debt x) t ys n ∧ amount x c n=z := by
  cases h : good x t ys <;>
    simp [collect,←calendar,h,List.mem_map,←received_iff,movement]
  constructor
  · rintro ⟨⟨_,_⟩,k,rfl,rfl,rfl⟩
    obtain ⟨m,g,j⟩ := (permits ..).mp k
    exact ⟨m,g,j,rfl⟩
  rintro ⟨m,g,j,rfl⟩
  exact ⟨(e,q),(permits ..).mpr ⟨m,g,j⟩,rfl,rfl,rfl⟩

theorem conservation (v x l c t ys e q z) (h : (e,q,z)∈collect v x l c t ys) :
    let n := volume (debt x) t ys
    let left := remainder x.loss.units c
    judgment v (oldCase x e c n) t (order x c)=some (.decided z) ∧
    x.loss.units=removed c+min n left+z.unpaid ∧
    n=min n left+z.excess ∧ c.prior+z.further=removed c := by
  obtain ⟨a,b,g,w,n,f,rfl⟩ := (record ..).mp h
  have u := (permits ..).mpr ⟨b,g,w⟩
  obtain ⟨j,m,k⟩ := preserved v x l c e q n u
  simp only [(received_iff ..).mpr f]
  exact ⟨sound v x l c e q t n u a.1,m,k,j⟩
end Dogma.Redress.Shared.Division.Money
