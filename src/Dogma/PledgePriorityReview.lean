import Dogma.PledgePriorityAction




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Priority

inductive Reading where
  | keepPriority
  | giveEffect
  deriving Repr, DecidableEq



structure Release where
  signer : Person
  beneficiary : Person
  target : Target
  request : Key
  choice : Choice
  cap : Nat
  deriving Repr, DecidableEq

abbrev Waiver := Item Release

structure Query where
  file : File
  act : Act
  reading : Reading := .keepPriority
  waiver : Option Waiver := none

def matchesRelease (q : Query) (p : Position) (w : Waiver) :=
  q.reading == .giveEffect &&
  w.uid != q.file.base.payment.paid.delivery.uid && w.uid != q.act.uid &&
  w.deal == q.act.deal && p.title.date.earlier w.time && w.time.earlier q.act.time &&
  w.what.signer == q.file.base.payment.primary.b.creditor &&
  w.what.beneficiary == p.title.successor.creditor &&
  w.what.target == q.act.what.target && w.what.request == q.act.uid &&
  w.what.choice == q.act.what.choice && decide (0 < w.what.cap)

def Applicable (q : Query) (p : Position) (w : Waiver) : Prop :=
  q.reading = .giveEffect ∧
  w.uid ≠ q.file.base.payment.paid.delivery.uid ∧ w.uid ≠ q.act.uid ∧
  w.deal = q.act.deal ∧ p.title.date.earlier w.time = true ∧ w.time.earlier q.act.time = true ∧
  w.what.signer = q.file.base.payment.primary.b.creditor ∧
  w.what.beneficiary = p.title.successor.creditor ∧
  w.what.target = q.act.what.target ∧ w.what.request = q.act.uid ∧
  w.what.choice = q.act.what.choice ∧ 0 < w.what.cap

theorem matchesRelease_iff (q p w) :
    matchesRelease q p w = true ↔ Applicable q p w := by
  simp [matchesRelease,Applicable,and_assoc]

def released (q : Query) (p : Position) : Nat :=
  match q.waiver with
  | some w =>
    if matchesRelease q p w then min w.what.cap q.act.what.claim.quantity else 0
  | none => 0


def Concession (q : Query) (p : Position) (k : Nat) : Prop :=
  ∀ n, 0 < n → (n ≤ k ↔ ∃ w, q.waiver = some w ∧ Applicable q p w ∧
    n ≤ w.what.cap ∧ n ≤ q.act.what.claim.quantity)

theorem released_iff (q : Query) (p : Position) (k : Nat) :
    released q p = k ↔ Concession q p k := by
  have basic : Concession q p (released q p) := by
    intro n pos
    cases h : q.waiver with
    | none => simp [h,released]; omega
    | some w =>
      cases t : matchesRelease q p w <;>
        simp [h,released,t,← matchesRelease_iff] <;> omega
  constructor
  · rintro rfl; exact basic
  intro h
  have same : ∀ n, 0 < n → (n ≤ released q p ↔ n ≤ k) :=
    fun n pos => (basic n pos).trans (h n pos).symm
  have a := same (released q p)
  have b := same k
  omega

theorem released_bound (q p) : released q p ≤ q.act.what.claim.quantity := by
  cases h : q.waiver <;> simp [released,h] <;> split <;> omega






def waiting (q : Query) (p : Position) : Option Nat :=
  if q.file.paper.kind = .collateral then
    some (if p.title.held = 0 then 0 else q.act.what.claim.quantity - released q p)
  else none

def OrderLimit (q : Query) (p : Position) (k : Nat) (result : Option Nat) : Prop :=
  (q.file.paper.kind ≠ .collateral → result = none) ∧
  (q.file.paper.kind = .collateral → ∃ n, result = some n ∧
    (p.title.held = 0 → n = 0) ∧ (0 < p.title.held → n + k = q.act.what.claim.quantity))

theorem waiting_iff (q p r) :
    waiting q p = r ↔ OrderLimit q p (released q p) r := by
  have b := released_bound q p
  by_cases kind : q.file.paper.kind = .collateral
  · cases r <;> simp [waiting,OrderLimit,kind] <;> split <;> omega
  · simp [waiting,OrderLimit,kind,eq_comm]

structure Row where
  position : Position
  availability : Access
  concession : Nat
  deferred : Option Nat
  deriving Repr, DecidableEq

def report (q : Query) (p : Position) : Row :=
  ⟨p, access q.file q.act p, released q p, waiting q p⟩

def review (q : Query) := (exercises q.file q.act).map (report q)

def Answer (q : Query) (r : Row) : Prop :=
  Exercise q.file q.act r.position ∧
  ComparisonAt q.file q.act r.position r.availability ∧
  Concession q r.position r.concession ∧
  OrderLimit q r.position r.concession r.deferred


theorem review_iff (q : Query) (r : Row) :
    r ∈ review q ↔ Answer q r := by
  constructor
  · intro h
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact ⟨(exercises_iff ..).mp m,(access_iff ..).mp rfl,
      (released_iff ..).mp rfl,(waiting_iff ..).mp rfl⟩
  · obtain ⟨p,x,k,d⟩ := r
    change (Exercise q.file q.act p ∧ ComparisonAt q.file q.act p x ∧
      Concession q p k ∧ OrderLimit q p k d) → _
    rintro ⟨m,c,w,o⟩
    rw [← (released_iff ..).mpr w] at o
    exact List.mem_map.mpr ⟨p,(exercises_iff ..).mpr m,by
      simp only [report,(access_iff ..).mpr c,(waiting_iff ..).mpr o,(released_iff ..).mpr w]⟩



theorem deferral_iff (q : Query) (p : Position) (n : Nat) (pos : 0 < n) :
    (∃ r ∈ review q, r.position = p ∧ r.deferred = some n) ↔
      Exercise q.file q.act p ∧ q.file.paper.kind = .collateral ∧
      0 < p.title.held ∧ n + released q p = q.act.what.claim.quantity := by
  have exactRow : (∃ r ∈ review q, r.position = p ∧ r.deferred = some n) ↔
      Exercise q.file q.act p ∧ waiting q p = some n := by
    constructor
    · rintro ⟨r,h,e,d⟩
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
      change u = p at e
      subst u
      exact ⟨(exercises_iff ..).mp m,d⟩
    · rintro ⟨m,d⟩
      exact ⟨_,List.mem_map.mpr ⟨p,(exercises_iff ..).mpr m,rfl⟩,rfl,d⟩
  rw [exactRow,waiting_iff]
  by_cases c : q.file.paper.kind = .collateral <;> simp [OrderLimit,c] <;> omega

def warnings (q : Query) := (review q).filter fun r => decide (0 < r.availability.loss)

theorem warnings_iff (q : Query) (r : Row) :
    r ∈ warnings q ↔ Answer q r ∧ Impeded q.file q.act r.position := by
  rw [warnings,List.mem_filter,review_iff,decide_eq_true_eq]
  exact and_congr_right fun h => by rw [← (access_iff ..).mpr h.2.1,loss_iff]



theorem despiteWaiver (q : Query) (p : Position) :
    (∃ r ∈ warnings q, r.position = p) ↔ p ∈ obstacles q.file q.act := by
  rw [obstacles_iff]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨a,b⟩ := (warnings_iff ..).mp h
    exact ⟨a.1,b⟩
  rintro ⟨m,i⟩
  have h : report q p ∈ review q :=
    List.mem_map.mpr ⟨p,(exercises_iff ..).mpr m,rfl⟩
  exact ⟨_,(warnings_iff ..).mpr ⟨(review_iff ..).mp h,i⟩,rfl⟩




abbrev Assessment := Query → Position → Evidence


def assessed (q : Query) (harm : Assessment) :=
  (review q).map fun r => (r,harm q r.position)

theorem assessed_iff (q : Query) (harm : Assessment) (r : Row) (v : Evidence) :
    (r,v) ∈ assessed q harm ↔ Answer q r ∧ harm q r.position = v := by
  simp [assessed,List.mem_map,review_iff]
  exact ⟨fun ⟨_,m,rfl,e⟩ => ⟨m,e⟩,fun ⟨m,e⟩ => ⟨_,m,rfl,e⟩⟩

def prohibited (q : Query) (harm : Assessment) :=
  (review q).filter fun r => harm q r.position == .yes

theorem prohibited_iff (q : Query) (harm : Assessment) (r : Row) :
    r ∈ prohibited q harm ↔ Answer q r ∧ harm q r.position = .yes := by
  simp [prohibited,List.mem_filter,review_iff]



theorem exerciseBan (q : Query) (harm : Assessment) (p : Position) :
    (∃ r ∈ prohibited q harm, r.position = p) ↔
      Exercise q.file q.act p ∧ harm q p = .yes := by
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨a,b⟩ := (prohibited_iff ..).mp h
    exact ⟨a.1,b⟩
  rintro ⟨a,b⟩
  exact ⟨report q p,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨p,(exercises_iff ..).mpr a,rfl⟩,(beq_iff_eq ..).mpr b⟩,rfl⟩

end Dogma.Personal.Transfer.Collateral.Priority
