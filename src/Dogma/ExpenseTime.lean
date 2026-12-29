import Dogma.ReplacementTotals



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
open Shares (Part Units)
open EventKeys (Unique)

def checkpoint (x : File) (t : Moment) : File := {x with assessed:=t,seen:=t}

def matchesNow (r : Reading) (x : File) (b : Bool) (p : Pay.Applied) :=
  decide (p.paid.uid ∉ Pay.used (center r x)) && p.paid.what.units==p.pieces.length &&
    EventKeys.distinct p.pieces && (parts r x b).any (Pay.matchesPart (center r x) p)

def Supported (r : Reading) (x : File) (b : Bool) (p : Pay.Applied) :=
  p.paid.uid ∉ Pay.used (center r x) ∧ p.paid.what.units=p.pieces.length ∧ Unique p.pieces ∧
  ∃ d, Entitled r x b d ∧ Qualifies (Pay.debt (center r x) d) p.paid ∧
    ∀ n∈p.pieces,n∈d.pieces

theorem matches_iff (r x b p) : matchesNow r x b p=true ↔ Supported r x b p := by
  simp only [matchesNow,Supported,Pay.matchesPart,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,direct_iff,part_iff,EventKeys.distinct_iff,decide_eq_true_eq,
    beq_iff_eq,and_assoc]

def early (r : Reading) (x : File) (us : List Use) (b : Bool) (p : Pay.Applied) (t : Moment) :=
  t.through x.assessed && t.earlier p.paid.time &&
    approveSet r (checkpoint x t) us && matchesNow r (checkpoint x t) b p

def Already (r : Reading) (x : File) (us : List Use) (b : Bool) (p : Pay.Applied) (t : Moment) :=
  t.through x.assessed=true ∧ Proven r (checkpoint x t) us ∧ Applies r (checkpoint x t) b p

theorem early_iff (r x us b p t) : early r x us b p t=true ↔ Already r x us b p t := by
  simp only [early,Already,Applies,Bool.and_eq_true,admit_iff,matches_iff,Supported,and_assoc]
  change _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  constructor
  · rintro ⟨a,c,h,k⟩
    exact ⟨a,h,c,k⟩
  · rintro ⟨a,h,c,k⟩
    exact ⟨a,c,h,k⟩

def ready (r : Reading) (x : File) (us : List Use) (cs : List Moment) (b : Bool)
    (p : Pay.Applied) :=
  (x.assessed.earlier p.paid.time || cs.any (early r x us b p)) && matchesNow r x b p

def Eligible (r : Reading) (x : File) (us : List Use) (cs : List Moment) (b : Bool)
    (p : Pay.Applied) :=
  (x.assessed.earlier p.paid.time=true ∨ ∃ t∈cs, Already r x us b p t) ∧ Supported r x b p

def admitPayments (r : Reading) (x : File) (us : List Use) (cs : List Moment) (b : Bool) :=
  Trace.ordered (Pay.money x.paid) && x.paid.all (ready r x us cs b)

def Record (r : Reading) (x : File) (us : List Use) (cs : List Moment) (b : Bool) :=
  Trace.Admissible (Pay.money x.paid) ∧ ∀ p∈x.paid, Eligible r x us cs b p

theorem record_iff (r x us cs b) : admitPayments r x us cs b=true ↔ Record r x us cs b := by
  simp only [admitPayments,ready,Record,Eligible,Bool.and_eq_true,Trace.ordered_iff,
    Bool.or_eq_true,List.all_eq_true,List.any_eq_true,early_iff,matches_iff]

theorem previous (r x us b) : Record r x us [] b ↔ Journal r x b := by
  simp [Record,Eligible,Journal,Supported,Applies]

theorem retained {r x us cs b} (h : Record r x us cs b) {p} (m : p∈x.paid)
    (n : ¬x.assessed.earlier p.paid.time=true) :
    ∃ t∈cs, t.earlier p.paid.time=true ∧ Proven r (checkpoint x t) us ∧
      Supported r (checkpoint x t) b p ∧ Supported r x b p := by
  obtain ⟨a,f⟩ := h.2 p m
  obtain ⟨t,q,_,v,k⟩ := a.resolve_left n
  exact ⟨t,q,k.1,v,k.2,f⟩

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
