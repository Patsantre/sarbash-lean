import Dogma.MixedPaymentProofs




set_option autoImplicit false
namespace Dogma.Amount.MixedPayment
open Components

structure Clause where
  term : Pact.Term
  partialPayments : Bool
  scheme : Scheme
  deriving DecidableEq, Repr

def number : Position → Nat
  | .first => 1
  | .second => 2
  | .third => 3
  | .last => 4

def priority (k : Scheme) : Pact.Kind → Nat
  | .costs => number k.costs
  | .fee => number k.charge
  | .body => number k.capital

def signed (b : Bond) (d : Item Clause) :=
  d.deal == b.deal && d.what.term.loan == b &&
  d.what.term.signedBy == b.debtor && d.what.term.acceptedBy == b.creditor &&
  d.what.partialPayments &&
  d.what.term.precedes.all (fun pair =>
    decide (priority d.what.scheme pair.1 < priority d.what.scheme pair.2))

def Signed (b : Bond) (d : Item Clause) : Prop :=
  d.deal = b.deal ∧ d.what.term.loan = b ∧
  d.what.term.signedBy = b.debtor ∧ d.what.term.acceptedBy = b.creditor ∧
  d.what.partialPayments = true ∧
  ∀ pair ∈ d.what.term.precedes,
    priority d.what.scheme pair.1 < priority d.what.scheme pair.2

theorem signed_iff (b d) : signed b d = true ↔ Signed b d := by
  simp [signed,Signed,List.all_eq_true,and_assoc]



theorem pact_iff (b : Bond) (e : Item Delivery) (d : Item Pact.Term) (s : Sequence) :
    let c : Item Clause := ⟨d.uid,d.deal,d.time,⟨d.what,true,strict ⟨s,.last⟩⟩⟩
    (Signed b c ∧ c.uid ≠ e.uid ∧ c.time.earlier e.time = true) ↔
      Pact.Compatible b e s (.actual d) := by
  have eq : priority (strict ⟨s,.last⟩) = Pact.position s := by
    funext i
    cases s <;> cases i <;> rfl
  simp only [Signed,Pact.Compatible,eq,true_and,and_assoc]
  constructor
  · rintro ⟨a,m,l,r,p,u,t⟩
    exact ⟨a,m,l,r,u,t,p⟩
  · rintro ⟨a,m,l,r,u,t,p⟩
    exact ⟨a,m,l,r,p,u,t⟩

inductive Terms where
  | silent
  | unknown
  | recorded (doc : Item Clause) (force : Evidence)
  deriving DecidableEq, Repr

inductive Ground where
  | ordinary
  | agreement (uid : Key) (scheme : Scheme)
  deriving DecidableEq, Repr



def Ground.scheme : Ground → Scheme
  | .ordinary => strict {}
  | .agreement _ k => k



def selectRule (b : Bond) (cut : Moment) : Terms → Option Ground
  | .silent => some .ordinary
  | .unknown => none
  | .recorded d v =>
    if signed b d && d.time.through cut then
      match v with
      | .yes => some (.agreement d.uid d.what.scheme)
      | .no => some .ordinary
      | _ => none
    else none

def Supported (b : Bond) (cut : Moment) (g : Ground) : Terms → Prop
  | .silent => g = .ordinary
  | .unknown => False
  | .recorded d v => Signed b d ∧ d.time.through cut = true ∧
      ((v = .yes ∧ g = .agreement d.uid d.what.scheme) ∨
       (v = .no ∧ g = .ordinary))

theorem select_iff (b cut t g) : selectRule b cut t = some g ↔ Supported b cut g t := by
  cases t with
  | silent => simp [selectRule,Supported,eq_comm]
  | unknown => simp [selectRule,Supported]
  | recorded d v =>
    by_cases h : Signed b d <;> cases v <;> cases m : d.time.through cut <;>
      simp [selectRule,Supported,signed_iff,h,m] <;> exact eq_comm

theorem contract_first {b cut d} (sig : Signed b d) (atCut : d.time.through cut = true) :
    selectRule b cut (.recorded d .yes) = some (.agreement d.uid d.what.scheme) ∧
    selectRule b cut (.recorded d .no) = some .ordinary ∧
    selectRule b cut (.recorded d .yes) ≠ some .ordinary := by
  simp [selectRule,(signed_iff ..).mpr sig,atCut]

structure Input where
  bond : Bond
  debt : Debt
  terms : Terms
  cut : Moment
  payments : List (Item Delivery)
  deriving DecidableEq, Repr

def before (e : Item Delivery) : Terms → Bool
  | .recorded d _ => d.uid != e.uid && d.time.earlier e.time
  | _ => true

def Prior (e : Item Delivery) : Terms → Prop
  | .recorded d _ => d.uid ≠ e.uid ∧ d.time.earlier e.time = true
  | _ => True

theorem before_iff (e t) : before e t = true ↔ Prior e t := by
  cases t <;> simp [before,Prior]



def admissible (f : Input) :=
  let p := volume f.bond f.cut f.payments
  Trace.ordered f.payments &&
  f.payments.all (fun e => Pact.validEntry f.bond f.debt e && e.time.through f.cut &&
    before e f.terms) && decide (0 < p) && decide (p < f.bond.units)

def Actual (f : Input) : Prop :=
  Trace.Admissible f.payments ∧
  (∀ e ∈ f.payments, Pact.Fits f.bond f.debt e ∧ e.time.through f.cut = true ∧
    Prior e f.terms) ∧
  ∃ p, Received f.bond f.cut f.payments p ∧ 0 < p ∧ p < f.bond.units

theorem admissible_iff (f) : admissible f = true ↔ Actual f := by
  simp [admissible,Actual,Trace.ordered_iff,List.all_eq_true,Pact.validEntry_iff,
    before_iff,← received_iff,and_assoc]




inductive Journal where
  | closed (left : Parts)
  | post (uid : Key) (paid : Parts) (next : Journal)
  | fractional (uid : Key) (due : Parts) (amount : Nat)
  deriving DecidableEq, Repr

def Journal.remaining : Journal → Option Parts
  | .closed s => some s
  | .post _ _ next => next.remaining
  | .fractional .. => none

def record (k : Scheme) (s : Parts) : List (Item Delivery) → Journal
  | [] => .closed s
  | e :: es =>
    match allocate k s e.what.units with
    | none => .fractional e.uid s e.what.units
    | some x => .post e.uid x (record k (rest s x) es)

inductive Follows (k : Scheme) : Parts → List (Item Delivery) → Journal → Prop
  | finish (s) : Follows k s [] (.closed s)
  | step {s es x r} (e : Item Delivery) (one : Shares k s e.what.units x)
      (later : Follows k (rest s x) es r) :
      Follows k s (e :: es) (.post e.uid x r)
  | stop {s es} (e : Item Delivery) (impossible : ¬ ∃ x, Shares k s e.what.units x) :
      Follows k s (e :: es) (.fractional e.uid s e.what.units)

theorem record_iff (k s es r) : record k s es = r ↔ Follows k s es r := by
  constructor
  · rintro rfl
    induction es generalizing s with
    | nil => exact .finish _
    | cons e es ih =>
      rw [record]
      cases a : allocate k s e.what.units with
      | none => exact .stop e ((no_integer_iff ..).mp a)
      | some x => exact .step e ((allocate_iff ..).mp a) (ih _)
  · intro h
    induction h with
    | finish => rfl
    | step e one _ ih => rw [record,(allocate_iff ..).mpr one]; simp only [ih]
    | stop e bad => rw [record,(no_integer_iff ..).mpr bad]

def evaluate (f : Input) : Option (Ground × Journal) :=
  if admissible f then
    (selectRule f.bond f.cut f.terms).map fun g =>
      (g, record g.scheme f.debt.parts f.payments)
  else none

theorem evaluate_iff (f g r) :
    evaluate f = some (g,r) ↔ Actual f ∧ Supported f.bond f.cut g f.terms ∧
      Follows g.scheme f.debt.parts f.payments r := by
  rw [← admissible_iff,← select_iff,← record_iff]
  unfold evaluate
  cases admissible f <;> cases selectRule f.bond f.cut f.terms <;> simp
  rintro rfl
  rfl

theorem no_delivery (b a t cut) : evaluate ⟨b,a,t,cut,[]⟩ = none := by
  simp [evaluate,admissible,volume]

theorem Actual.nonempty {f} (h : Actual f) : ∃ e, e ∈ f.payments := by
  obtain ⟨p,rec,pos,_⟩ := h.2.2
  rw [← received_iff] at rec
  cases a : f.payments with
  | nil => rw [a,volume] at rec; omega
  | cons e _ => exact ⟨e,by simp⟩

theorem Actual.size {f} (h : Actual f) : f.debt.parts.total = f.bond.units := by
  obtain ⟨e,mem⟩ := h.nonempty
  exact (h.2.1 e mem).1.2.2.2.1

theorem Actual.volume_eq {f} (h : Actual f) :
    volume f.bond f.cut f.payments = sum (f.payments.map (·.what.units)) := by
  rw [← tally]
  have m : f.payments.filter (fun e => e.time.through f.cut && f.bond.direct e) =
      f.payments := by
    have ok := h.2.1
    generalize f.payments = es at ok ⊢
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨fit,atCut,_⟩ := ok e (by simp)
      have rest := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
      simp [List.filter,atCut,(direct_iff ..).mpr fit.1,rest]
  rw [accepted,m]

theorem Follows.combined {k s es r} (h : Follows k s es r) {z}
    (done : r.remaining = some z) :
    ∃ x, Shares k s (sum (es.map (·.what.units))) x ∧ rest s x = z := by
  induction h with
  | finish s =>
    have eq : z = s := (Option.some.inj done).symm
    have zero : Shares k s 0 ⟨0,0,0,0⟩ := by
      refine ⟨by simp [Within], ?_, ?_⟩
      · simp [Ranked,pool,tranche,partAt,Parts.total]
      · intro i
        cases i <;> cases k.place _ <;> simp [value,atPos,pool,tranche,partAt]
    exact ⟨_,zero,by simp [rest,eq]⟩
  | @step s es x r e one _ ih =>
    obtain ⟨y,two,u⟩ := ih done
    refine ⟨_,one.combine two,?_⟩
    rw [← u]
    simp only [rest,add,Nat.sub_sub]
  | stop => cases done

theorem balance_sheet {f g r z} (h : evaluate f = some (g,r)) (done : r.remaining = some z) :
    ∃ p x, Received f.bond f.cut f.payments p ∧ 0 < p ∧ p < f.bond.units ∧
      Shares g.scheme f.debt.parts p x ∧ x.total = p ∧ add x z = f.debt.parts ∧
      z.total + p = f.bond.units := by
  obtain ⟨actual,_,steps⟩ := (evaluate_iff ..).mp h
  obtain ⟨p,received,lo,hi⟩ := actual.2.2
  obtain ⟨x,hx,rfl⟩ := steps.combined done
  have eq := (received_iff ..).mpr received
  rw [actual.volume_eq] at eq
  rw [eq] at hx
  have size := actual.size
  have used := hx.total
  have closed := subtract _ _ hx.1
  exact ⟨p,x,received,lo,hi,hx,by omega,hx.remainder.1,by omega⟩




inductive Posted : Journal → Nat → Key → Parts → Prop
  | here {uid x next} : Posted (.post uid x next) 0 uid x
  | later {uid x next n id y} (h : Posted next n id y) :
      Posted (.post uid x next) (n+1) id y

theorem Follows.origin {k s es r} (h : Follows k s es r) {n u x} (a : Posted r n u x) :
    ∃ e ∈ es, e.uid = u ∧ x.total ≤ e.what.units := by
  induction h generalizing n u x with
  | finish => cases a
  | stop => cases a
  | step e one _ ih =>
    cases a with
    | here => exact ⟨e,by simp,rfl,by rw [one.total]; omega⟩
    | later t =>
      obtain ⟨b,m,v⟩ := ih t
      exact ⟨b,List.mem_cons_of_mem _ m,v⟩

theorem Follows.once {k s es r} (h : Follows k s es r) (ok : Trace.Admissible es)
    {n m u x y} (a : Posted r n u x) (b : Posted r m u y) : n = m ∧ x = y := by
  induction h generalizing n m u x y with
  | finish => cases a
  | stop => cases a
  | @step s es z t e _ tail ih =>
    cases ok with
    | cons _ _ good sep =>
      have absent {i w} (v : Posted t i e.uid w) : False := by
        obtain ⟨d,hd,id,_⟩ := tail.origin v
        exact (sep d hd).1 id.symm
      cases a with
      | here =>
        cases b with
        | here => exact ⟨rfl,rfl⟩
        | later v => exact False.elim (absent v)
      | later v =>
        cases b with
        | here => exact False.elim (absent v)
        | later w =>
          obtain ⟨rfl,rfl⟩ := ih good v w
          exact ⟨rfl,rfl⟩

theorem single_use {f g r} (h : evaluate f = some (g,r)) {n m uid x y unit i j}
    (a : Posted r n uid x) (b : Posted r m uid y)
    (u : Assigned x unit i) (v : Assigned y unit j) : n = m ∧ i = j := by
  obtain ⟨facts,_,steps⟩ := (evaluate_iff ..).mp h
  obtain ⟨rfl,rfl⟩ := steps.once facts.1 a b
  exact ⟨rfl,no_double u v⟩

theorem strict_series (o s es) :
    (record (strict o) s es).remaining = some (series o s (es.map (·.what.units))) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [record,strict_paid,Journal.remaining,List.map,series,remains]
    exact ih _


theorem strict_file {f g r} (h : evaluate f = some (g,r)) (o : Order) (same : g.scheme = strict o) :
    r.remaining = file o f.debt.parts f.bond f.cut f.payments := by
  obtain ⟨facts,_,steps⟩ := (evaluate_iff ..).mp h
  obtain ⟨e,mem⟩ := facts.nonempty
  obtain ⟨⟨q,money,ne,_⟩,_⟩ := facts.2.1 e mem
  have act : f.bond.conduct = .doAct := q.2.2.1.2.2.1
  rw [← (record_iff ..).mpr steps,same,strict_series]
  apply Eq.symm
  rw [file_iff]
  have received := (received_iff ..).mp facts.volume_eq
  exact ⟨facts.1,facts.size,money,ne,act,_,_,received,(apply_iff ..).mp rfl,
    ((series_iff ..).mp rfl)⟩




theorem Follows.full_entry {k s es r} (h : Follows k s es r)
    (short : sum (es.map (·.what.units)) < s.total) {n uid x} (row : Posted r n uid x) :
    ∃ e ∈ es, e.uid = uid ∧ x.total = e.what.units := by
  induction h generalizing n uid x with
  | finish => cases row
  | stop => cases row
  | @step s es y next e one _ ih =>
    simp only [List.map,sum] at short
    cases row with
    | here => exact ⟨e,by simp,rfl,one.total.trans (Nat.min_eq_left (by omega))⟩
    | later v =>
      have after := one.remainder.2.2.2.1
      obtain ⟨b,m,g⟩ := ih (by omega) v
      exact ⟨b,List.mem_cons_of_mem _ m,g⟩

theorem each_unit {f g r} (ok : evaluate f = some (g,r)) {n uid x}
    (row : Posted r n uid x) :
    ∃ e ∈ f.payments, e.uid = uid ∧
      ∀ unit, unit < e.what.units ↔ ∃ i, Assigned x unit i := by
  obtain ⟨facts,_,steps⟩ := (evaluate_iff ..).mp ok
  obtain ⟨p,rec,_,hi⟩ := facts.2.2
  rw [← received_iff,facts.volume_eq] at rec
  obtain ⟨e,m,id,size⟩ := steps.full_entry (by rw [rec,facts.size]; exact hi) row
  exact ⟨e,m,id,fun unit => by rw [assigned_iff,size]⟩

end Dogma.Amount.MixedPayment
