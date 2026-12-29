import Dogma.ExpenseTime
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
open Shares (Part Units)
open EventKeys (Unique)

theorem recoverable (r x us cs b) (h : Record r x us cs b) :
    ∀ n ∈ Pay.assigned x.paid, n ∈ Shares.covered (parts r x b) := by
  intro n m
  obtain ⟨p,q,j⟩ := (Joint.collect ..).mp m
  obtain ⟨_,_,_,_,d,k,_,u⟩ := h.2 p q
  exact (units_iff ..).mpr ⟨d,k,u n j⟩


theorem account_iff (r x us cs b z) (h : Record r x us cs b) :
    Pay.statement (parts r x b) x.paid = z ↔ Account r x b z := by
  have s := Shares.net _ _ (Shares.distinct _) (recoverable _ _ _ _ _ h)
  have cap := Shares.capped (Pay.assigned x.paid)
  have count := cash x.paid (fun p m => (h.2 p m).2.2.1)
  constructor
  · rintro rfl
    refine ⟨rfl,rfl,rfl,s,?_⟩
    simp only [Pay.statement,count]
    omega
  cases z with
  | mk d t p n k =>
    simp only [Account,Pay.statement,Shares.total,Pay.Result.mk.injEq]
    omega


def read (r : Reading) (x : File) (us : List Use) (cs : List Moment) : List (Bool × Pay.Result) :=
  if approveSet r x us then
    (x.liable.options.filter fun b => admitPayments r x us cs b).map
      fun b => (b,Pay.statement (parts r x b) x.paid)
  else []


theorem reads (r x us cs b z) : (b,z) ∈ read r x us cs ↔
    Proven r x us ∧ x.liable.allows b = true ∧ Record r x us cs b ∧ Account r x b z := by
  cases e : approveSet r x us <;> simp only [read,e,←admit_iff,Bool.false_eq_true,if_false,if_true]
  · simp
  simp only [List.mem_map,List.mem_filter,Evidence.option_iff,record_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨p,q⟩,rfl,h⟩
    exact ⟨True.intro,p,q,(account_iff _ _ _ _ _ _ q).mp h⟩
  rintro ⟨_,p,q,h⟩
  exact ⟨b,⟨p,q⟩,rfl,(account_iff _ _ _ _ _ _ q).mpr h⟩


theorem exactOld (r x us b z) :
    (b,z)∈read r x us [] ↔ (b,z)∈InvoiceBook.read r x us := by
  rw [reads,InvoiceBook.reads,previous]

theorem keep {r x us b z} (h : (b,z)∈InvoiceBook.read r x us) (cs) :
    (b,z)∈read r x us cs := by
  obtain ⟨p,a,⟨m,y⟩,q⟩ := (InvoiceBook.reads ..).mp h
  exact (reads ..).mpr ⟨p,a,⟨m, fun i e => ⟨Or.inl (y i e).1,(y i e).2⟩⟩,q⟩

theorem allocation (r x us cs b z) (h : (b,z) ∈ read r x us cs) :
    z.balance + z.applied = z.due ∧ z.applied + z.repeated = z.sent ∧
    (z.applied = z.sent ↔ Unique (Pay.assigned x.paid)) ∧
    (z.repeated = 0 ↔ Unique (Pay.assigned x.paid)) ∧
    (z.balance + z.sent = z.due ↔ Unique (Pay.assigned x.paid)) := by
  obtain ⟨_,_,j,_,s,p,u,v⟩ := (reads ..).mp h
  have count := cash x.paid (fun a m => (j.2 a m).2.2.1)
  simp only [← Shares.amount,← count,← s,← p]
  refine ⟨u,v,?_,?_,?_⟩ <;> constructor <;> intro m <;> omega

theorem two (r x us cs b z) (h : (b,z) ∈ read r x us cs) (p q) (e : x.paid = [p,q]) :
    z.repeated = 0 ↔ ∀ n ∈ p.pieces, n ∉ q.pieces := by
  have j := ((reads ..).mp h).2.2.1.2
  rw [e] at j
  have a := (j p (by simp)).2.2.2.1
  have c := (j q (by simp)).2.2.2.1
  rw [(allocation r x us cs b z h).2.2.2.1,e]
  change Unique (p.pieces ++ (q.pieces ++ [])) ↔ _
  simp only [List.append_nil,split,a,c,true_and]


def rejected (r : Reading) (x : File) (us : List Use) (cs : List Moment) (b : Bool) :=
  x.paid.filter fun p => !ready r x us cs b p

theorem rejection (r x us cs b p) :
    p∈rejected r x us cs b ↔ p∈x.paid ∧ ¬Eligible r x us cs b p := by
  simp only [rejected,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    ready,Eligible,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,early_iff,matches_iff]

structure Report where
  original : File
  dates : List Moment
  basis : Bool
  ordered : Bool
  byCase : List (Bool × List Pay.Applied)
  results : List (Bool × Pay.Result)

def inspect (r : Reading) (x : File) (us : List Use) (cs : List Moment) : Report :=
  ⟨x,cs,approveSet r x us,Trace.ordered (Pay.money x.paid),
   x.liable.options.map (fun b => (b,rejected r x us cs b)),read r x us cs⟩

theorem feedback (r x us cs b) :
    (∃ z, (b,z)∈(inspect r x us cs).results) ↔
      (inspect r x us cs).basis=true ∧ (inspect r x us cs).ordered=true ∧
        (b,[])∈(inspect r x us cs).byCase := by
  have k : rejected r x us cs b = [] ↔ ∀ p∈x.paid, Eligible r x us cs b p := by
    constructor
    · intro h p m
      apply Classical.byContradiction
      intro e
      have f := (rejection ..).mpr ⟨m,e⟩
      simp [h] at f
    · intro h
      cases j : rejected r x us cs b with
      | nil => rfl
      | cons u vs =>
        obtain ⟨m,z⟩ := (rejection r x us cs b u).mp (by rw [j];exact .head _)
        exact False.elim (z (h u m))
  simp only [inspect,reads,Record,admit_iff,Trace.ordered_iff,List.mem_map,
    Prod.mk.injEq,Evidence.option_iff]
  constructor
  · rintro ⟨_,a,q,⟨o,w⟩,_⟩
    exact ⟨a,o,b,q,rfl,k.mpr w⟩
  · rintro ⟨a,o,j,q,rfl,v⟩
    have h : Record r x us cs j := ⟨o,k.mp v⟩
    exact ⟨_,a,q,h,(account_iff _ _ _ _ _ _ h).mp rfl⟩

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
