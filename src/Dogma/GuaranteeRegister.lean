import Dogma.GuaranteeLedger
import Dogma.GuaranteeSeparate



set_option autoImplicit false
namespace Dogma.Guarantee.Register
open Guarantee.Call Guarantee.Ledger
abbrev Docket := List Request
def keys : Docket → Bool
  | [] => true
  | f::fs => fs.all (fun x => f.main.demand != x.main.demand) && keys fs
def Separate : Docket → Prop
  | [] => True
  | f::fs => (∀ x ∈ fs, f.main.demand ≠ x.main.demand) ∧ Separate fs

theorem keys_iff (fs) : keys fs=true ↔ Separate fs := by
  induction fs <;> simp_all [keys,Separate,List.all_eq_true]
theorem identity {fs} (h : Separate fs) {x y : Request} (hx : x ∈ fs) (hy : y ∈ fs)
    (e : x.main.demand=y.main.demand) : x=y := by
  induction fs with
  | nil => cases hx
  | cons z zs ih =>
    rw [Separate] at h
    rcases List.mem_cons.mp hx with q|u <;> rcases List.mem_cons.mp hy with r|v
    · exact q.trans r.symm
    · subst x; exact False.elim (h.1 _ v e)
    · subst y; exact False.elim (h.1 _ u e.symm)
    · exact ih h.2 u v

def filed (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (f : Request) :=
  paperwork g p f && f.subject==g.object && decide (0<f.requested) && decide (f.requested≤cap) &&
    (Review.arrived f).any fun t =>
      (Review.point t).through cut && Review.submitted g p f (chosen p f.main.sent t)
def opened (f : Request) (e : Item Payment) :=
  f.main.demand==e.what.call &&
    (Review.arrived f).any (fun t => (Review.point t).earlier e.time)
def regular (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (f : Request) :=
  filed g p cap cut f && decide (total (applyTo g f.main.demand cut) xs ≤ f.requested) &&
    Bundle.covers p.required f.main.annexes
def justified (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (fs : Docket) :=
  decide (g.quantity=Obligations.IndependentGuarantee.Quantity.fixed cap) &&
    keys fs && fs.all (regular g p cap cut xs) && decide (total (allowed g cut) xs ≤ cap) &&
    xs.all (fun e => !allowed g cut e || fs.any (fun f => opened f e))

def Proper (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (f : Request) :=
  paperwork g p f=true ∧ f.subject=g.object ∧ 0<f.requested ∧ f.requested≤cap ∧
    (∃ u, Review.arrived f=some u ∧ (Review.point u).through cut=true ∧
      Review.submitted g p f (chosen p f.main.sent u)=true) ∧
    total (applyTo g f.main.demand cut) xs ≤ f.requested ∧ Bundle.Fits p.required f.main.annexes

theorem regular_iff (g p n t xs f) : regular g p n t xs f=true ↔ Proper g p n t xs f := by
  cases a : Review.arrived f <;> simp [regular,Proper,filed,a,Option.any,Bundle.covers_iff,and_assoc]
theorem open_iff (f e) : opened f e=true ↔ f.main.demand=e.what.call ∧
    ∃ u, Review.arrived f=some u ∧ (Review.point u).earlier e.time=true := by
  cases a : Review.arrived f <;> simp [opened,a,Option.any]
def Supported (g : Undertaking) (p : Rule) (cap : Nat) (cut : Moment) (xs : History) (fs : Docket) :=
  g.quantity=Obligations.IndependentGuarantee.Quantity.fixed cap ∧ Separate fs ∧
    (∀ f ∈ fs, Proper g p cap cut xs f) ∧ total (allowed g cut) xs ≤ cap ∧
    ∀ e ∈ xs, allowed g cut e=true → ∃ f ∈ fs, opened f e=true

theorem coverage (g p n t xs fs) : justified g p n t xs fs=true ↔ Supported g p n t xs fs := by
  have h (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [justified,Supported,Bool.and_eq_true,keys_iff,decide_eq_true_eq,
    List.all_eq_true,regular_iff,h,List.any_eq_true,and_assoc]


def discharge (g : Undertaking) (p : Rule) (n : Nat) (f : Request) (fs : Docket)
    (t : Moment) (xs : History) :=
  if justified g p n t xs (f::fs) then Ledger.balance g f.main.demand n f.requested t xs else none

theorem discharge_iff (g p n f fs t xs z) : discharge g p n f fs t xs=some z ↔
    Supported g p n t xs (f::fs) ∧ Trace.Admissible xs ∧
    z.grossLimit=n ∧ z.remainingLimit=n-total (allowed g t) xs ∧
    z.onDemand=min z.remainingLimit (f.requested-total (applyTo g f.main.demand t) xs) := by
  by_cases h : Supported g p n t xs (f::fs)
  · have a : Settlement.Calculates silent t.day g.quantity n := by rw [h.1]; exact .inl rfl
    simp [discharge,coverage,h,report_iff,a]
  · simp [discharge,coverage,h]

theorem explains (g p n f fs t xs z) (h : discharge g p n f fs t xs=some z)
    (e : Item Payment) (m : e ∈ xs) (paid : allowed g t e=true) :
    ∃ r ∈ f::fs, Proper g p n t xs r ∧ r.main.demand=e.what.call ∧
      (∃ u, Review.arrived r=some u ∧ (Review.point u).earlier e.time=true) ∧
      (∀ s ∈ f::fs, s.main.demand=e.what.call → s=r) := by
  obtain ⟨_,sep,all,_,who⟩ := ((discharge_iff ..).mp h).1
  obtain ⟨r,mr,a⟩ := who _ m paid
  obtain ⟨id,earlier⟩ := (open_iff ..).mp a
  exact ⟨r,mr,all _ mr,id,earlier,fun s ms eq => identity sep ms mr (eq.trans id.symm)⟩

theorem funded (g p n f fs t xs z) (h : discharge g p n f fs t xs=some z) :
    total (allowed g t) xs+z.remainingLimit=n ∧
    z.onDemand+total (allowed g t) xs≤n ∧
    z.onDemand+total (applyTo g f.main.demand t) xs≤f.requested := by
  obtain ⟨⟨_,_,all,cap,_⟩,_,_,a,b⟩ := (discharge_iff ..).mp h
  have u := (all f (.head _)).2.2.2.2.2.1
  omega

theorem withinFace (g p n f fs t xs z) (h : discharge g p n f fs t xs=some z) :
    ∀ r ∈ f::fs, 0<r.requested ∧ r.requested≤n := by
  intro r hr
  have a := ((discharge_iff ..).mp h).1.2.2.1 _ hr
  exact ⟨a.2.2.1,a.2.2.2.1⟩

end Dogma.Guarantee.Register
