import Dogma.PieceOrderBook
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Amount.PieceOrder
open Components MixedPayment



def category : Pact.Kind → Line
  | .costs => .costs
  | .fee => .charge
  | .body => .capital

def ahead (l m : Line) : List Lot → Bool
  | [] => true
  | a::xs => (a.kind != m || !(xs.any fun e => e.kind==l)) && ahead l m xs

def Priority (l m : Line) : List Lot → Prop
  | [] => True
  | a::xs => (a.kind=m → ∀ e∈xs, e.kind≠l) ∧ Priority l m xs

theorem ahead_iff (l m xs) : ahead l m xs=true ↔ Priority l m xs := by
  induction xs with
  | nil => simp [Priority,ahead]
  | cons a xs ih =>
    by_cases k : a.kind=m <;> simp [Priority,ahead,ih,k,← Bool.not_eq_true,List.any_eq_true]

structure Clause where
  term : Pact.Term
  partialPayments : Bool
  lots : List Lot
  deriving DecidableEq, Repr

abbrev Document := Item Clause




structure Data where
  bond : Bond
  debt : Debt
  cut : Moment
  payments : List (Item Delivery)
  deriving DecidableEq, Repr

def Data.old (f : Data) (t : Terms) : Input := ⟨f.bond,f.debt,t,f.cut,f.payments⟩
def unpack (f : Input) : Data := ⟨f.bond,f.debt,f.cut,f.payments⟩

def agrees (f : Data) (d : Document) :=
  let a := d.what.term
  let xs := d.what.lots
  d.deal==f.bond.deal && a.loan==f.bond && a.signedBy==f.bond.debtor &&
    a.acceptedBy==f.bond.creditor && d.what.partialPayments && d.time.through f.cut &&
    total xs==f.debt.parts && xs.all (fun e => decide (0 < e.cap)) &&
    a.precedes.all (fun p => ahead (category p.1) (category p.2) xs) &&
    f.payments.all (fun e => d.uid != e.uid && d.time.earlier e.time)

def Agreement (f : Data) (d : Document) :=
  let a := d.what.term
  let xs := d.what.lots
  d.deal=f.bond.deal ∧ a.loan=f.bond ∧ a.signedBy=f.bond.debtor ∧ a.acceptedBy=f.bond.creditor ∧
  d.what.partialPayments=true ∧ d.time.through f.cut=true ∧ total xs=f.debt.parts ∧
  (∀ e ∈ xs, 0 < e.cap) ∧
  (∀ p ∈ a.precedes, Priority (category p.1) (category p.2) xs) ∧
  ∀ e ∈ f.payments, d.uid≠e.uid ∧ d.time.earlier e.time=true

theorem agreement_iff (f d) : agrees f d=true ↔ Agreement f d := by
  simp [agrees,Agreement,List.all_eq_true,ahead_iff,and_assoc]

theorem eligible {f : Data} {d : Document}
    (a : Agreement f d) (b : Actual (f.old .silent)) :
    gross f.payments < size d.what.lots ∧ size d.what.lots=f.bond.units := by
  have h := congrArg Parts.total a.2.2.2.2.2.2.1
  rw [sumAll] at h
  have size := h.trans b.size
  obtain ⟨n,m,_,k⟩ := b.2.2
  rw [←received_iff,b.volume_eq] at m
  change gross f.payments=n at m
  exact ⟨by rw [m,size];exact k,size⟩

inductive Instructions where
  | previous (terms : Terms)
  | parts (doc : Document) (applies : Evidence)

inductive LegalBasis where
  | prior (g : MixedPayment.Ground)
  | specific (uid : Key) (xs : List Lot)
  deriving DecidableEq, Repr

def ordinary (f : Data) (t : Terms) :=
  (MixedPayment.evaluate (f.old t)).map fun (g,j) => (LegalBasis.prior g,j)

def evaluate (f : Data) : Instructions → Option (LegalBasis × Journal)
  | .previous t => ordinary f t
  | .parts d force =>
    if agrees f d && admissible (f.old .silent) then
      match force with
      | .yes => some (.specific d.uid d.what.lots,write d.what.lots 0 f.payments)
      | .no => ordinary f .silent
      | _ => none
    else none

theorem existing (a : Input) :
    evaluate (unpack a) (.previous a.terms)=
      (MixedPayment.evaluate a).map (fun (g,j) => (LegalBasis.prior g,j)) := rfl

theorem effective_iff (f d b j) :
    evaluate f (.parts d .yes)=some (b,j) ↔
      Agreement f d ∧ Actual (f.old .silent) ∧
      b=.specific d.uid d.what.lots ∧ Steps d.what.lots 0 f.payments j := by
  simp only [evaluate,steps_iff,Nat.zero_add]
  have step : (agrees f d && admissible (f.old .silent))=true ↔ Agreement f d ∧ Actual (f.old .silent) := by
    simp [agreement_iff,admissible_iff]
  by_cases h : Agreement f d ∧ Actual (f.old .silent)
  · have le := Nat.le_of_lt (eligible h.1 h.2).1
    rw [if_pos (step.mpr h)]
    simp [h.1,h.2,le,eq_comm (a:=b)]
  · rw [if_neg (fun a => h (step.mp a))]
    constructor
    · intro k; contradiction
    · rintro ⟨a,m,_⟩
      exact (h ⟨a,m⟩).elim

theorem ineffective (f d) (p : Agreement f d) (m : Actual (f.old .silent)) :
    evaluate f (.parts d .no)=ordinary f .silent := by
  simp [evaluate,agreement_iff,admissible_iff,p,m]

theorem unresolved (f d) :
    evaluate f (.parts d .unknown)=none ∧ evaluate f (.parts d .conflict)=none := by
  simp [evaluate]

end Dogma.Amount.PieceOrder
