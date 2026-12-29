import MixERefund
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger


structure Dated (α : Type) where
  day : Day
  order : Nat
  data : α
  deriving Repr, DecidableEq

inductive Cut where
  | beforeRow (day : Day) (order : Nat)
  | throughRow (day : Day) (order : Nat)
  | evening (day : Day)
  deriving Repr, DecidableEq

def dayOf : Cut → Day
  | .beforeRow d _ | .throughRow d _ | .evening d => d

def visibleAt {α : Type} (t : Cut) (r : Dated α) : Bool :=
  match t with
  | .beforeRow d j => r.day < d || (r.day == d && r.order < j)
  | .throughRow d j => r.day < d || (r.day == d && r.order ≤ j)
  | .evening d => decide (r.day ≤ d)

def readAt {α : Type} (t : Cut) (r : Option (Dated α)) : Option α :=
  r.bind fun z => if visibleAt t z then some z.data else none

inductive Shares where
  | open | excluded | equal | own (n : Money)
  deriving Repr, DecidableEq

inductive Transition where
  | open | byAgreement | byNature | forD (part : Money) (fullOnly : Bool)
  deriving Repr, DecidableEq



structure Grounds where
  shares : Shares := .open
  transfer : Transition := .open
  surety : Option Bool := none
  refund : Option Bool := none
  priority : Option Path := none
  deriving Repr, DecidableEq


inductive Status where
  | unknown | excluded | otherTerms | displaced | supported | unavailable
  deriving Repr, DecidableEq

def warrant : Option Bool → Status
  | some true => .supported
  | some false => .excluded
  | none => .unknown

def division (g : Grounds) (q : Path) : Status :=
  match g.shares with
  | .open => .unknown
  | .excluded => .excluded
  | .equal => if q = .equalPair then .supported else .otherTerms
  | .own n => if q = .agreedShare n then .supported else .otherTerms

def basis (g : Grounds) (q : Path) : Status :=
  match q with
  | .equalPair | .agreedShare _ => division g q
  | .incomingRight .. =>
    match g.transfer with
    | .open => .unknown
    | .byAgreement | .byNature => .excluded
    | .forD n strict => if q = .incomingRight n strict then .supported else .otherTerms
  | .suretyRight => warrant g.surety
  | .refund => warrant g.refund
  | .agreedSubstitute _ | .repeatRegress => .unavailable

def status (g : Grounds) (q : Path) : Status :=
  if basis g q = .supported ∧ q.pool = .credited ∧ g.priority.any (fun r => q != r)
  then .displaced else basis g q

theorem priority {g : Grounds} {r q : Path} (fixed : g.priority = some r)
    (pool : q.pool = .credited) (eligible : basis g q = .supported) :
    (status g q = .supported ↔ q = r) ∧ (status g q = .displaced ↔ q ≠ r) := by
  by_cases h : q = r
  · subst r; simp [status,eligible,fixed,pool,Option.any]
  simp [status,eligible,fixed,pool,Option.any,h]



structure Term where
  first : Option Day
  clear : Option Bool
  deriving Repr, DecidableEq

structure Facts where
  grounds : EventId → Option (Dated Grounds)
  maturity : EventId → Path → Option (Dated Term)

def onIssue (F : Facts) (e : Event) : Grounds :=
  (readAt (.throughRow e.day e.order) (F.grounds e.id)).getD {}



def allowed (F : Facts) (b : Book) : Allows := fun i q =>
  ∃ l, b.lookup i = some l ∧ status (onIssue F l.event) q = .supported

theorem allowed_here {F : Facts} {b : Book} {i : EventId} {l : Line}
    (hit : b.lookup i = some l) (q : Path) :
    allowed F b i q ↔ status (onIssue F l.event) q = .supported := by
  simp [allowed,hit]

theorem local_plan {p : Rules} {b v : Book} {F : Facts} {π : Plan}
    (ext : Extends b v) (sb : State p b) (sv : State p v)
    (valid : Consistent p (allowed F v) v π) :
    Consistent p (allowed F b) b π := by
  have old := restrict_plan ext sb sv valid
  have same (i : EventId) (q : Path) (l : Line) (hit : b.lookup i = some l) :
      allowed F b i q ↔ allowed F v i q := by
    obtain ⟨mem,rfl⟩ := Compare.D.findSource hit
    rw [allowed_here hit,allowed_here (uniqueLine sv.sound.once (keep ext mem)).1]
  refine ⟨old.paid,?_,?_⟩
  · intro i k q l hit pick
    obtain ⟨pool,ok,r⟩ := old.basis i k q l hit pick
    exact ⟨pool,(same i q l hit).mpr ok,r⟩
  · rintro i k q ⟨pool,ok,y,d,m,l,hit,src⟩
    exact old.complete i k q ⟨pool,(same i q l hit).mp ok,y,d,m,l,hit,src⟩

inductive Enforcement where
  | nilLimit | satisfied | missingTerm | early (first : Day)
  | blocked | unknownDefences | payable (n : Money)
  deriving Repr, DecidableEq

def enforce (t : Cut) (proof : Option Term) (c : Claim) : Enforcement :=
  if c.limit = 0 then .nilLimit
  else if c.due = 0 then .satisfied
  else match proof with
    | some ⟨some first,clear⟩ =>
      if dayOf t < first then .early first
      else match clear with
        | some true => .payable c.due
        | some false => .blocked
        | none => .unknownDefences
    | _ => .missingTerm

theorem enforceable (t : Cut) (proof : Option Term) (c : Claim) (n : Nat) :
    enforce t proof c = .payable n ↔
      0 < c.due ∧ n = c.due ∧ ∃ d, proof = some ⟨some d,some true⟩ ∧ d ≤ dayOf t := by
  by_cases zero : c.due = 0
  · by_cases z : c.limit = 0 <;> simp [enforce,zero,z]
  have pos : c.limit ≠ 0 := fun eq => zero (by simp [Claim.due,eq])
  have gt := Nat.pos_of_ne_zero zero
  cases proof with
  | none => simp [enforce,pos,zero]
  | some z =>
    obtain ⟨first,clear⟩ := z
    cases first with
    | none => simp [enforce,pos,zero]
    | some d =>
      by_cases early : dayOf t < d
      · simp [enforce,pos,zero,early,Nat.not_le_of_gt early]
      cases clear with
      | none => simp [enforce,pos,zero,early]
      | some v =>
        cases v <;> simp [enforce,pos,zero,early,Nat.le_of_not_gt early,gt]
        exact eq_comm

inductive Finding where
  | gap (g : Gap)
  | conditional (c : Claim) (s : Status)
  | alternative (c : Claim)
  | title (c : Claim) (stage : Enforcement)
  deriving Repr, DecidableEq

def assess (F : Facts) (t : Cut) (π : Plan) (p : Rules) (b : Book) (i : EventId)
    (q : Path) : Finding :=
  match query p b i q with
  | .error g => .gap g
  | .ok c =>
    let g := ((b.lookup i).map fun l => onIssue F l.event).getD {}
    if status g q ≠ .supported then .conditional c (status g q)
    else if π i q.pool ≠ some q then .alternative c
    else .title c (enforce t (readAt t (F.maturity i q)) c)

def erase : Finding → Except Gap Claim
  | .gap g => .error g
  | .conditional c _ | .alternative c | .title c _ => .ok c

theorem erase_assess (F : Facts) (t : Cut) (π : Plan) (p : Rules) (b : Book)
    (i : EventId) (q : Path) : erase (assess F t π p b i q) = query p b i q := by
  unfold assess
  cases query p b i q <;> simp only
  · rfl
  split <;> first | rfl | split <;> rfl

theorem title_iff {F : Facts} {t : Cut} {π : Plan} {p : Rules} {b : Book}
    {i : EventId} {q : Path} {c : Claim} {stage : Enforcement}
    (st : State p b) (v : Consistent p (allowed F b) b π) :
    assess F t π p b i q = .title c stage ↔
      query p b i q = .ok c ∧ π i q.pool = some q ∧
      stage = enforce t (readAt t (F.maturity i q)) c := by
  constructor
  · intro h
    have r : query p b i q = .ok c := by rw [← erase_assess F t π, h]; rfl
    simp only [assess,r] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i sel
    exact ⟨r,Classical.byContradiction sel,(Finding.title.inj h).2.symm⟩
  · rintro ⟨r,pick,rfl⟩
    obtain ⟨⟨l,hit,_⟩,_⟩ := (query_iff st.sound.balance).mp r
    have ok := (allowed_here hit _).mp (v.basis _ _ _ l hit pick).2.1
    simp [assess,r,hit,pick,ok]

end Mixed.E
