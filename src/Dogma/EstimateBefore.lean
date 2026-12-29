import Dogma.EstimateBoth



set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth.Preliminary

structure Outline where
  debt : Bond
  currency : Key
  key : Key
  bank : Person
  cap : Nat
  fee : Nat

def extract (p : Plan) : Outline :=
  ⟨p.base.debt,p.base.currency,(End.Accord.text p.base.x).id,p.parties.guarantor,
    p.base.x.limit,p.base.pact.price⟩

def observed (p : Outline) (t : Moment) (a : Prior) :=
  a.debt.key != p.debt.key && a.debt.deal != p.debt.deal &&
    a.debt.debtor != a.debt.creditor && a.debt.object==.money p.currency &&
    a.debt.direct a.receipt && a.receipt.what.units==a.debt.units &&
    a.receipt.time.through a.seen && a.seen.through t

def Observed (p : Outline) (t : Moment) (a : Prior) :=
  a.debt.key≠p.debt.key ∧ a.debt.deal≠p.debt.deal ∧
    a.debt.debtor≠a.debt.creditor ∧ a.debt.object=.money p.currency ∧
    Qualifies a.debt a.receipt ∧ a.receipt.what.units=a.debt.units ∧
    a.receipt.time.through a.seen=true ∧ a.seen.through t=true

theorem observed_iff (p t a) : observed p t a=true ↔ Observed p t a := by
  simp [observed,Observed,direct_iff,and_assoc]



def late (p : Outline) (t : Moment) (own : Bool) (a : DatedBill) :=
  observed p t a.prior && a.prior.debt.debtor==p.debt.debtor &&
    (a.prior.debt.creditor==p.bank)==own && a.due.earlier a.prior.receipt.time

def Delay (p : Outline) (h : History) (t : Moment) (own : Bool) :=
  ∃ a ∈ h.bills, Observed p t a.prior ∧ a.prior.debt.debtor=p.debt.debtor ∧
    (a.prior.debt.creditor=p.bank ↔ own=true) ∧
    a.due.earlier a.prior.receipt.time=true

theorem delay_iff (p h t own) : (History.bills h).any (late p t own) = true ↔
    Delay p h t own := by
  cases own <;> simp [Delay,late,List.any_eq_true,observed_iff,and_assoc]




def repeated (p : Outline) (t : Moment) (b : Person) (a : LaterDemand) :=
  let g := a.security
  let d := a.demand
  observed p t a.prior && a.prior.debt.creditor==b &&
    issue .applicant g a.prior.debt a.instruction && g.id != p.key &&
    g.object==.money p.currency && g.quantity==.fixed a.prior.debt.units &&
    g.issued.through a.prior.receipt.time && a.prior.receipt.uid != d.uid &&
    d.deal==g.id && called g d.what && decide (d.what.amount≤a.prior.debt.units) &&
    a.prior.receipt.time.earlier d.time && d.time.through a.prior.seen &&
    decide (d.time.day≤g.last)

def Signal (p : Outline) (h : History) (t : Moment) (b : Person) :=
  ∃ a ∈ h.demands, Observed p t a.prior ∧ a.prior.debt.creditor=b ∧
    issue .applicant a.security a.prior.debt a.instruction=true ∧
    a.security.id≠p.key ∧ a.security.object=.money p.currency ∧
    a.security.quantity=.fixed a.prior.debt.units ∧
    a.security.issued.through a.prior.receipt.time=true ∧ a.prior.receipt.uid≠a.demand.uid ∧
    a.demand.deal=a.security.id ∧ called a.security a.demand.what=true ∧
    a.demand.what.amount≤a.prior.debt.units ∧ a.prior.receipt.time.earlier a.demand.time=true ∧
    a.demand.time.through a.prior.seen=true ∧ a.demand.time.day≤a.security.last

def warning (p : Outline) (h : History) (t : Moment) (b : Person) :=
  h.demands.any (repeated p t b)

theorem signal_iff (p h t b) : warning p h t b=true ↔ Signal p h t b := by
  simp [Signal,warning,repeated,List.any_eq_true,observed_iff,and_assoc]

theorem signalSource (p h t b) (s : warning p h t b=true) :
    ∃ a ∈ h.demands, a.prior.receipt.what.recipient=b ∧
      a.prior.receipt.what.units=a.prior.debt.units ∧
      a.demand.what.byWhom=b ∧ a.demand.what.toWhom=a.security.parties.guarantor ∧
      0<a.demand.what.amount ∧ a.prior.receipt.time.earlier a.demand.time=true ∧
      a.demand.time.through a.prior.seen=true ∧ a.prior.seen.through t=true := by
  obtain ⟨a,m,k,w,i,_,_,_,_,_,_,call,_,l,r,_⟩ := (signal_iff ..).mp s
  obtain ⟨_,_,_,_,⟨_,_,q,_⟩,v,_,u⟩ := k
  obtain ⟨_,_,_,_,_,_,_,_,x,_⟩ := (links ..).mp i
  obtain ⟨_,y,z,_,_,n⟩ := (called_iff ..).mp call
  exact ⟨a,m,q.2.1.symm.trans w,v,y.trans (x.symm.trans w),z,n,l,r,u⟩

theorem unseen (p h t b a) (later : a.prior.seen.through t=false) :
    warning p {h with demands:=a::h.demands} t b=warning p h t b := by
  simp [warning,repeated,observed,later]

def fits (p : Outline) (t : Moment) (who : Person) (s : Statement) :=
  s.owner==who && s.currency==p.currency && s.asOf==t

def Fits (p : Outline) (t : Moment) (who : Person) (s : Statement) :=
  s.owner=who ∧ s.currency=p.currency ∧ s.asOf=t

theorem fits_iff (p t who s) : fits p t who s=true ↔ Fits p t who s := by
  simp [fits,Fits,and_assoc]

theorem agreesSignal (p h t b) :
    warning (extract p) h t b=EstimateBoth.warning p h t b := rfl

theorem agreesDelay (p : Plan) (h : History) (t : Moment) (b : Bool)
    (a : p.base.debt.debtor=p.parties.principal) :
    h.bills.any (late (extract p) t b)=h.bills.any (EstimateBoth.late p t b) := by
  have e : late (extract p) t b=EstimateBoth.late p t b := by
    funext x
    simp only [late,extract,a,EstimateBoth.late]
    rfl
  rw [e]

def visible (h : History) (t : Moment) : History :=
  ⟨h.bills.filter (fun a => a.prior.seen.through t),
   h.demands.filter (fun a => a.prior.seen.through t)⟩

def items (h : History) := h.bills.map DatedBill.prior ++ h.demands.map LaterDemand.prior
def keys (h : History) := (items h).map (fun a => a.receipt.uid) ++ h.demands.map (fun a => a.demand.uid)
def valid (p : Outline) (t : Moment) (h : History) :=
  (items h).all (observed p t) && EventKeys.distinct (keys h) &&
    Many.distinct ((items h).map (fun a => (a.debt.deal,a.debt.key))) &&
    Many.distinct (h.demands.map (fun a => a.security.id))
def Coherent (p : Outline) (t : Moment) (h : History) :=
  (∀ a∈items h,Observed p t a) ∧ EventKeys.Unique (keys h) ∧
    Many.Distinct ((items h).map (fun a => (a.debt.deal,a.debt.key))) ∧
    Many.Distinct (h.demands.map (fun a => a.security.id))
theorem valid_iff (p t h) : valid p t h=true ↔ Coherent p t h := by
  simp only [valid,Coherent,Bool.and_eq_true,List.all_eq_true,observed_iff,
    EventKeys.distinct_iff,Many.distinct_iff,and_assoc]

theorem noCopies (p t h) (u : Coherent p t h) (a b : Prior) (m : a ∈ items h)
    (n : b ∈ items h) (k : a.receipt.uid=b.receipt.uid) : a=b := by
  have same : ∀ (xs : List Prior) (ys : List Key),EventKeys.Unique
      (xs.map (fun x => x.receipt.uid) ++ ys) → a ∈ xs → b ∈ xs → a=b := by
    intro xs
    induction xs with
    | nil => intro _ _ z;cases z
    | cons x xs ih =>
      intro ys good i j
      simp only [List.map_cons,List.cons_append] at good
      cases good with
      | add no tail =>
        rcases List.mem_cons.mp i with rfl|v <;> rcases List.mem_cons.mp j with rfl|w
        · rfl
        · exact (no (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨_,w,k.symm⟩))).elim
        · exact (no (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨_,v,k⟩))).elim
        · exact ih ys tail v w
  exact same _ _ u.2.1 m n
end Dogma.Guarantee.EstimateBoth.Preliminary
