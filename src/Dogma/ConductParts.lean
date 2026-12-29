import Dogma.Batch
import Dogma.Origins




set_option autoImplicit false
namespace Dogma.ConductParts
open Exchange.Batch

structure Series where
  order : Quality.Order
  policy : Instalments.Policy
  rows : List Quality.Event
  deriving DecidableEq, Repr

def Series.acts (s : Series) := s.rows.map Quality.Event.act
def Series.receipts (s : Series) := (s.rows.filter Quality.Event.received).map Quality.Event.act



def checkRow (s : Series) (e : Quality.Event) :=
  let q := Quality.inspect .together s.order e
  q.partiesObject && q.receipt && q.time && q.place == .yes &&
    Instalments.mustTake s.policy (unpaid s.order.claim s.receipts e.act) e.act

def Fits (s : Series) (e : Quality.Event) : Prop :=
  Qualifies s.order.claim e.act ∧ e.received = true ∧
  (e.act.time.day < s.order.due.day ∨
    e.act.time.day = s.order.due.day ∧ e.act.time.pos ≤ s.order.due.pos) ∧
  Standard.Allowed .together s.order.atPlace e.place ∧
  ∃ n, Received s.order.claim e.act.time (prior s.receipts e.act) n ∧
    Instalments.Due s.policy {s.order.claim with units := s.order.claim.units - n} e.act

theorem row_iff (s e) : checkRow s e = true ↔ Fits s e := by
  simp [checkRow,Quality.inspect,Fits,direct_iff,Moment.through_iff,
    Standard.correct_iff,Instalments.must_iff,unpaid,← received_iff,and_assoc]


def exact (s : Series) :=
  !s.rows.isEmpty && Trace.ordered s.acts && s.rows.all (checkRow s) &&
    volume s.order.claim s.order.due s.receipts == s.order.claim.units

def Exact (s : Series) :=
  s.rows ≠ [] ∧ Trace.Admissible s.acts ∧ (∀ e ∈ s.rows, Fits s e) ∧
  Received s.order.claim s.order.due s.receipts s.order.claim.units

theorem exact_iff (s) : exact s = true ↔ Exact s := by
  have h : s.rows.isEmpty = false ↔ s.rows ≠ [] := by
    cases s.rows <;> simp [List.isEmpty]
  simp [exact,Exact,h,Trace.ordered_iff,List.all_eq_true,row_iff,received_iff,and_assoc]

def live (s : Series) (start : Moment) :=
  s.acts.all fun a => a.uid != s.order.claim.source && start.earlier a.time

def Live (s : Series) (start : Moment) :=
  ∀ a ∈ s.acts, a.uid ≠ s.order.claim.source ∧ start.earlier a.time = true

def complete (s : Series) (start : Moment) :=
  s.order.claim.debtor != s.order.claim.creditor && Origin.money s.order.claim.object &&
    exact s && live s start

theorem live_iff (s t) : live s t = true ↔ Live s t := by
  simp [live,Live,List.all_eq_true]

theorem complete_iff (s t) : complete s t = true ↔
    s.order.claim.debtor ≠ s.order.claim.creditor ∧ (∃ k, s.order.claim.object = .money k) ∧
    Exact s ∧ Live s t := by
  simp [complete,Origin.money_iff,exact_iff,live_iff,and_assoc]

theorem Exact.allTaken {s} (h : Exact s) : s.receipts = s.acts := by
  have every : ∀ e ∈ s.rows, e.received = true := fun e m => (h.2.2.1 e m).2.1
  have same (xs : List Quality.Event) (v : ∀ e ∈ xs, e.received = true) :
      xs.filter Quality.Event.received = xs := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      simp [List.filter,v e (by simp),ih (fun x m => v x (List.mem_cons_of_mem _ m))]
  rw [Series.receipts,same _ every]
  rfl

theorem Exact.each {s} (h : Exact s) {x} (m : x ∈ s.acts) :
    Qualifies s.order.claim x ∧ x.time.through s.order.due = true := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  have f := h.2.2.1 e he
  exact ⟨f.1,(Moment.through_iff ..).mpr f.2.2.1⟩



theorem Exact.sum {s} (h : Exact s) :
    s.acts.foldr (fun x n => x.what.units + n) 0 = s.order.claim.units := by
  have raw (xs : Entries) (sub : ∀ x ∈ xs, x ∈ s.acts) :
      xs.foldr (fun x n => x.what.units + n) 0 = volume s.order.claim s.order.due xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨d,t⟩ := h.each (sub x (by simp))
      rw [List.foldr,volume,if_pos ⟨t,(direct_iff ..).mpr d⟩,
        ih (fun y m => sub y (List.mem_cons_of_mem _ m))]
  rw [raw s.acts (fun _ m => m),← h.allTaken]
  exact (received_iff ..).mpr h.2.2.2



theorem Exact.partBasis {s} (h : Exact s) (ordinary : s.policy.threshold = .ordinary)
    {e} (m : e ∈ s.rows) {n} (prev : Received s.order.claim e.act.time
      (prior s.receipts e.act) n) (lt : e.act.what.units < s.order.claim.units - n) :
    s.policy.separable = true ∧ s.policy.together = false ∧
    ∃ k ∈ s.policy.provisions,
      (s.policy.sources = .citation ∨ k.basis ≠ .act) ∧ Instalments.Matches e.act k := by
  obtain ⟨_,_,_,_,u,pu,due⟩ := h.2.2.1 e m
  have eu : u = n := ((received_iff ..).mpr pu).symm.trans ((received_iff ..).mpr prev)
  subst u
  rcases due with ⟨_,eq⟩ | ⟨⟨_,_,sep,whole⟩,k|⟨st,_⟩⟩
  · exact False.elim ((Nat.ne_of_lt lt) eq)
  · exact ⟨sep,whole,k⟩
  · rw [ordinary] at st
    contradiction


theorem Exact.atCut {s} (h : Exact s) (t : Moment)
    (seen : ∀ x ∈ s.acts, x.time.through t = true) :
    balance s.order.claim t s.acts = ⟨s.order.claim.units,0,0⟩ := by
  have same (xs : Entries) (sub : ∀ x ∈ xs, x ∈ s.acts) :
      volume s.order.claim t xs = volume s.order.claim s.order.due xs := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      have m := sub e (by simp)
      simp only [volume,seen e m,(h.each m).2,ih (fun x a => sub x (List.mem_cons_of_mem _ a))]
  have a := (received_iff ..).mpr h.2.2.2
  rw [h.allTaken] at a
  simp [balance,same s.acts (fun _ m => m),a,settle]

theorem Exact.positive {s} (h : Exact s) : 0 < s.order.claim.units := by
  have a := (received_iff ..).mpr h.2.2.2
  rw [h.allTaken] at a
  have nonempty : s.acts ≠ [] := by
    have hh := h.1
    unfold Series.acts
    cases k : s.rows with
    | nil => exact False.elim (hh k)
    | cons => simp
  cases k : s.acts with
  | nil => exact False.elim (nonempty k)
  | cons x xs =>
    have ⟨d,t⟩ := h.each (x := x) (by rw [k]; simp)
    rw [k,volume,if_pos ⟨t,(direct_iff ..).mpr d⟩] at a
    have := d.2.2.2
    omega


theorem single_iff (o : Quality.Order) (p : Instalments.Policy) (e : Quality.Event) :
    Exact ⟨o,p,[e]⟩ ↔ Quality.Exact .together o e ∧ e.received = true := by
  constructor
  · intro h
    have f : Fits ⟨o,p,[e]⟩ e := h.2.2.1 e (by simp)
    obtain ⟨q,g,t,w,_⟩ := f
    have amount := (received_iff ..).mpr h.2.2.2
    rw [h.allTaken] at amount
    have d := (direct_iff ..).mpr q
    have a := (Moment.through_iff ..).mpr t
    change o.claim.direct e.act = true at d
    change e.act.time.through o.due = true at a
    refine ⟨⟨q,?_,t,w⟩,g⟩
    simpa [Series.acts,volume,d,a] using amount
  · rintro ⟨⟨q,n,t,w⟩,g⟩
    have d := (direct_iff ..).mpr q
    have a := (Moment.through_iff ..).mpr t
    refine ⟨by simp,(Trace.ordered_iff _).mp rfl,?_,?_⟩
    · intro x m
      have eq : x = e := by simpa using m
      subst x
      refine ⟨q,g,t,w,0,?_,Or.inl ⟨q,by simp [n]⟩⟩
      have no : e.act.time.earlier e.act.time = false := by simp [Moment.earlier]
      simp [← received_iff,Series.receipts,g,prior,no,volume]
    · simp [← received_iff,Series.receipts,g,volume,d,a,n]

end Dogma.ConductParts
