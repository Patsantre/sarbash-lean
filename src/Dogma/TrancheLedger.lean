import Dogma.TrancheOrder
import Dogma.LiveDuty
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Life Life.Ledger Revision Integrated

def person (d : Duty) (k : Life.Person) (l : Line) :=
  match l.event.fact with
  | .paid p a w _ => p==d.debtor && a==k && w==d.debtor
  | _ => false

def netted (d : Duty) (l : Line) :=
  match l.event.fact with
  | .offsetApplied w _ => w==d.debtor
  | _ => false

def belongs (c : Surety.Contract) (d : Duty) (k : Life.Person) (l : Line) : Bool :=
  match l.event.fact with
  | .agreed .. => false
  | _ => l.credited==0 || (before c.issued l.event &&
    l.event.debt==d.paid.debt && (person d k l || netted d l))

def cashLine (d : Duty) (k : Life.Person) (l : Line) : Row :=
  ⟨l.event.id,person d k l,l.credited⟩
def earlier (b : Book) (d : Duty) := b.entries.filter (fun l => before l.event d.paid)
def disclose (b : Book) (d : Duty) :=
  ((earlier b d).filter (fun l => decide (0<l.credited))).map (cashLine d b.terms.creditor)

def Self (d : Duty) (k : Life.Person) (l : Line) :=
  ∃ n, l.event.fact=.paid d.debtor k d.debtor n

theorem person_iff (d k l) : person d k l=true ↔ Self d k l := by
  cases h : l.event.fact <;> simp [person,Self,h,and_assoc]

theorem visible (b d r) :
    r ∈ disclose b d ↔
    ∃ l ∈ b.entries, before l.event d.paid=true ∧ 0<l.credited ∧
      r.source=l.event.id ∧ r.paid=l.credited ∧ (r.cash=true ↔ Self d b.terms.creditor l) := by
  simp only [disclose,earlier,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨l,⟨⟨t,h⟩,u⟩,rfl⟩
    exact ⟨l,t,h,u,rfl,rfl,person_iff ..⟩
  · rintro ⟨l,t,h,u,p,q,k⟩
    rw [←person_iff] at k
    have eq : r.cash=person d b.terms.creditor l := by
      cases a : r.cash <;> cases b' : person d b.terms.creditor l <;> simp_all
    refine ⟨l,⟨⟨t,h⟩,u⟩,?_⟩
    cases r; simp only [cashLine,Row.mk.injEq] at *;exact ⟨p.symm,eq.symm,q.symm⟩

def unchangedDebtor (l : Line) :=
  match l.event.fact with
  | .agreed .. => false
  | _ => true

theorem unchangedDebtor_iff (l : Line) :
    unchangedDebtor l=true ↔ ∀ x a b, l.event.fact≠.agreed x a b := by
  cases h : l.event.fact <;> simp [unchangedDebtor,h]

def Fits (b : Book) (c : Surety.Contract) (d : Duty) (l : Line) :=
  b.terms.original=d.debtor ∧
  c.issued.fact=.security d.debtor c.limit c.subsidiary ∧
  l.event=d.paid ∧ l.prior=l.credited ∧ 0<l.credited ∧
  (earlier b d).all (belongs c d b.terms.creditor)=true ∧
  (sum true (disclose b d)+sum false (disclose b d)+l.credited=b.terms.principal) ∧
  Valid (totals (min c.limit b.terms.principal) l.credited (disclose b d)) ∧
  b.entries.all unchangedDebtor=true
instance (b c d l) : Decidable (Fits b c d l) := by unfold Fits;infer_instance

theorem sameThroughEnd (b c d l) (h : Fits b c d l) :
    ∀ k ∈ b.entries, ∀ x a r, k.event.fact≠.agreed x a r := by
  intro k mem
  exact (unchangedDebtor_iff k).mp (List.all_eq_true.mp h.2.2.2.2.2.2.2.2 k mem)

theorem what (b c d l) (h : Fits b c d l) (r) (e : r ∈ disclose b d) :
    ∃ x ∈ b.entries, before c.issued x.event=true ∧ before x.event l.event=true ∧
      x.event.debt=d.paid.debt ∧ r.source=x.event.id ∧ r.paid=x.credited ∧ 0<x.credited ∧
      ((r.cash=true ∧ Self d b.terms.creditor x) ∨
        (r.cash=false ∧ ∃ n, x.event.fact=.offsetApplied d.debtor n)) := by
  obtain ⟨x,t,p,a,i,m,u⟩ := (visible ..).mp e
  have k := List.all_eq_true.mp h.2.2.2.2.2.1 x (List.mem_filter.mpr ⟨t,p⟩)
  have j : x.credited≠0 := Nat.ne_of_gt a
  rw [←person_iff] at u
  rw [h.2.2.1]
  refine ⟨x,t,?_,p,?_,i,m,a,?_⟩
  all_goals cases q : x.event.fact <;>
    simp [belongs,person,netted,q,j,Self,and_assoc] at k u ⊢
  all_goals first | exact k.1 | exact k.2.1 | exact ⟨u.mpr k.2.2,k.2.2⟩ |
    exact ⟨u,k.2.2⟩

end Dogma.Repeat.Slice
