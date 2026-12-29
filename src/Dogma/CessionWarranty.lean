import Dogma.ConveyanceCases
set_option autoImplicit false
namespace Dogma.Cession.Warranty

inductive Voice where | printed | context
  deriving DecidableEq, Repr
def respondent (v : Voice) (a : Move) := match v with
  | .printed => a.debtor
  | .context => a.old
theorem reading (a : Move) :
    respondent .printed a = respondent .context a ↔ a.debtor = a.old := Iff.rfl

inductive Duration where | existing | future (last : Nat)
  deriving DecidableEq, Repr
inductive WarrantyRule where | enumerated | explanation
  deriving DecidableEq, Repr
inductive Condition where
  | notYet | pending | evidence | excepted | absent | short (byUnits : Nat) | fits
  deriving DecidableEq, Repr

structure Inventory where
  switchDay : Nat
  duration : Duration
  complete : Nat
  born : Option Nat
  promised : Nat
  actual : Nat

def volume (a : Inventory) (day : Nat) : Condition :=
  if a.complete < day then .evidence
  else if a.born.any (· ≤ day) then
    if a.actual < a.promised then .short (a.promised - a.actual) else .fits
  else .absent

def inspectOn (v : WarrantyRule) (a : Inventory) (t : Nat) : Condition :=
  if t < a.switchDay then .notYet else
    match a.duration with
    | .existing => volume a a.switchDay
    | .future d =>
      if v=.enumerated then .excepted
      else if d < a.switchDay then .evidence
      else if t < d then .pending
      else volume a d

theorem absence (a : Inventory) (day : Nat) :
    volume a day = .absent ↔ day ≤ a.complete ∧ ∀ d, a.born = some d → day < d := by
  cases e : a.born <;> simp [volume,e,Option.any] <;> (repeat' split) <;> simp_all <;> omega

theorem shortfall (a : Inventory) (day amount : Nat) :
    volume a day = .short amount ↔ day ≤ a.complete ∧ (∃ d, a.born = some d ∧ d ≤ day) ∧
      0 < amount ∧ amount + a.actual = a.promised := by
  cases e : a.born <;> simp [volume,e,Option.any] <;> (repeat' split) <;> simp_all <;> omega

theorem asWas (v : WarrantyRule) (a : Inventory) (t : Nat) (h : a.duration=.existing) :
    inspectOn v a t = .absent ↔ a.switchDay ≤ t ∧ a.switchDay ≤ a.complete ∧
      ∀ d, a.born = some d → a.switchDay < d := by
  simp [inspectOn,h,← absence]
  split <;> simp_all <;> omega

theorem asPromised (a : Inventory) (t last : Nat) (h : a.duration=.future last) :
    inspectOn .explanation a t = .absent ↔
     a.switchDay ≤ last ∧ last ≤ t ∧ last ≤ a.complete ∧
      ∀ d, a.born = some d → last < d := by
  simp [inspectOn,h,← absence]
  (repeat' split) <;> simp_all <;> omega

theorem notNow (a : Inventory) (d t : Nat) (h : a.duration=.future d) (p : a.switchDay ≤ t) :
    inspectOn .enumerated a t = .excepted := by simp [inspectOn,h,Nat.not_lt.mpr p]

inductive Concern where
  | foundational (defect : Key)
  | authority
  | prior (earlier : Move)
  | objection (ground : Key)
  | furtherLaw (term : Key)
  | furtherPact (term : Key)
  deriving DecidableEq, Repr

structure Finding where
  deal : Deal
  key : Key
  actor : Person
  time : Nat
  known : Nat
  why : Concern
  established : Bool
  attributable : Bool
  assignment : Move

def rivals (x y : Move) :=
  x.id != y.id && x.deal==y.deal && x.key==y.key && x.old==y.old && x.debtor==y.debtor &&
    x.next != y.next && x.old != x.next && y.old != y.next &&
    x.old != x.debtor && x.next != x.debtor && y.next != y.debtor

def matched (m : Move) (c : Concern) : Bool := match c with
  | .prior prev => rivals prev m && prev.date.earlier m.date
  | _ => true

def inTime (time : Nat) : Concern → Bool
  | .prior prev => decide (prev.date.day ≤ time)
  | _ => true

def reaches (m : Move) (t seen : Nat) (x : Finding) : Bool :=
  x.assignment == m && x.deal == m.deal && x.key == m.key && x.actor == m.old && x.established && x.attributable &&
    x.time ≤ t && x.time ≤ x.known && x.known ≤ seen && inTime x.time x.why && matched m x.why

def shift (agreed : List Key) (allowed : Bool) : Concern → Bool
  | .objection id => allowed && decide (id ∈ agreed)
  | _ => false

def defects (m : Move) (xs : List Finding) (t seen : Nat) (agreed : List Key) (allowed : Bool) :=
  (xs.filter (fun x => reaches m t seen x && !shift agreed allowed x.why)).map Finding.why

theorem scope (m : Move) (t seen : Nat) (x : Finding) :
    reaches m t seen x=true ↔ x.assignment=m ∧ x.deal=m.deal ∧ x.key=m.key ∧ x.actor=m.old ∧
      x.established=true ∧ x.attributable=true ∧ x.time ≤ t ∧ x.time ≤ x.known ∧ x.known ≤ seen ∧
      inTime x.time x.why=true ∧ matched m x.why=true := by
  simp [reaches,Bool.and_eq_true,and_assoc]

theorem appears (m : Move) (xs : List Finding) (t seen : Nat) (agreed : List Key)
    (allowed : Bool) (c : Concern) :
    c ∈ defects m xs t seen agreed allowed ↔
      ∃ x ∈ xs, reaches m t seen x=true ∧ x.why=c ∧ shift agreed allowed c=false := by
  simp [defects,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro ⟨x,⟨i,h,j⟩,e⟩
    exact ⟨x,i,h,e,e ▸ j⟩
  · rintro ⟨x,i,h,e,j⟩
    exact ⟨x,⟨i,h,e ▸ j⟩,e⟩

theorem earlierDay (m p : Move) (xs : List Finding) (t seen : Nat) (agreed : List Key)
    (allowed : Bool) (h : Concern.prior p ∈ defects m xs t seen agreed allowed) :
    p.date.day ≤ t ∧ p.date.day ≤ seen ∧ p.date.earlier m.date=true := by
  obtain ⟨x,_,a,e,_⟩ := (appears ..).mp h
  obtain ⟨_,_,_,_,_,_,xt,known,obs,ok,b⟩ := (scope ..).mp a
  rw [e] at ok b
  simp [inTime] at ok
  exact ⟨Nat.le_trans ok xt,Nat.le_trans (Nat.le_trans ok known) obs,(Bool.and_eq_true .. ▸ b).2⟩

theorem onlyAccepted (agreed : List Key) (id : Key) (allowed : Bool) :
    shift agreed allowed (.objection id)=true ↔ allowed=true ∧ id ∈ agreed := by
  simp [shift,Bool.and_eq_true]


structure Cover where
  surety : Person
  forWhom : Person
  owedTo : Person
  secured : Key
  deal : Key
  transfer : Key
  currency : Key
  source : Key
  basis : Ground
  cap : Nat
  effective : Bool
  deriving DecidableEq, Repr

def bound (m : Move) (c : Cover) :=
  c.surety==m.old && c.forWhom==m.debtor && c.owedTo==m.next && c.secured==m.key && c.deal==m.deal && c.transfer==m.id && c.effective



def secure (m : Move) (c : Option Cover) (face paid due t : Nat) (bad : Bool) : Option Nat :=
  if t < m.date.day then none else match c with
  | none => some 0
  | some p => if !bound m p then none else if bad then none else
      some (if due < t then min p.cap (face-paid) else 0)

theorem responsible (m : Move) (p : Cover) (face paid due t : Nat) (bad : Bool) :
    (∃ n, secure m (some p) face paid due t bad = some n ∧ 0 < n) ↔
    (p.surety=m.old ∧ p.forWhom=m.debtor ∧ p.owedTo=m.next ∧ p.secured=m.key ∧ p.deal=m.deal ∧ p.transfer=m.id ∧ p.effective=true) ∧
    m.date.day ≤ t ∧ bad=false ∧ due < t ∧ 0 < p.cap ∧ paid < face := by
  have h : bound m p=true ↔ (p.surety=m.old ∧ p.forWhom=m.debtor ∧ p.owedTo=m.next ∧
      p.secured=m.key ∧ p.deal=m.deal ∧ p.transfer=m.id ∧ p.effective=true) := by simp [bound,Bool.and_eq_true,and_assoc]
  rw [← h]
  by_cases before : t < m.date.day
  · simp [secure,before,Nat.not_le.mpr before]
  cases e : bound m p <;> cases bad <;> simp [secure,e,before,Nat.le_of_not_lt before]
  split <;> omega

theorem capLimit (m : Move) (p : Cover) (face paid due t n : Nat) (bad : Bool)
    (h : secure m (some p) face paid due t bad = some n) :
    n ≤ p.cap ∧ n+min face paid ≤ face := by
  by_cases before : t < m.date.day
  · simp [secure,before] at h
  simp [secure,before] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> omega
def clean (s : Share) (t : Moment) (ps : List (Item Delivery)) :=
  onMoney s.acquired.b && Trace.ordered ps &&
    ps.all (fun p => p.uid != s.source && s.atDate.earlier p.time &&
      p.time.through t && s.acquired.b.direct p)

theorem clean_iff (s t ps) :
    clean s t ps = true ↔ onMoney s.acquired.b = true ∧ Trace.Admissible ps ∧
      ∀ p ∈ ps, p.uid ≠ s.source ∧ s.atDate.earlier p.time = true ∧
        p.time.through t = true ∧ Qualifies s.acquired.b p := by
  simp [clean,List.all_eq_true,Trace.ordered_iff,direct_iff,and_assoc]

def sameCurrency (r : Right) (c : Option Cover) :=
  c.all (fun p => r.b.object==.money p.currency)

theorem sameCurrency_iff (r c) :
    sameCurrency r c=true ↔ ∀ p, c=some p → r.b.object=.money p.currency := by
  cases c <;> simp [sameCurrency,Option.all]

def forDebt (r : Right) (c : Option Cover) :=
  sameCurrency r c && c.all (fun p => r.b.source==p.source && r.b.basis==p.basis)

theorem forDebt_iff (r c) :
    forDebt r c=true ↔ ∀ p, c=some p →
      r.b.object=.money p.currency ∧ r.b.source=p.source ∧ r.b.basis=p.basis := by
  cases c <;> simp [forDebt,sameCurrency,Option.all,and_assoc]



def afterSale (r : Right) (m : Move) (a : Bargain) (known : Option Moment) (permitted : Bool)
    (c : Option Cover) (ps : List (Item Delivery)) (t : Moment) (bad : Bool) :
    Option (Share × Nat) :=
  (change r ⟨m,.agreement a,known⟩ t permitted).bind (fun s =>
    if clean s t ps && forDebt r c then
      (secure m c s.acquired.b.units (Dogma.volume s.acquired.b t ps) s.acquired.terms.due.day t.day bad).map
        (fun n => (s,n))
    else none)

theorem sale_iff (r m a known permitted c ps t bad s n) :
    afterSale r m a known permitted c ps t bad = some (s,n) ↔
    Change r ⟨m,.agreement a,known⟩ t permitted s ∧ clean s t ps = true ∧ forDebt r c=true ∧
      ∃ q, Received s.acquired.b t ps q ∧ secure m c s.acquired.b.units q s.acquired.terms.due.day t.day bad = some n := by
  simp only [afterSale,Option.bind_eq_some,change_iff,← received_iff]
  constructor
  · rintro ⟨z,h,k⟩
    split at k
    · next cleanZ =>
        cases p : secure m c z.acquired.b.units (Dogma.volume z.acquired.b t ps) z.acquired.terms.due.day t.day bad with
        | none => simp [p] at k
        | some u =>
          rw [p] at k
          change some (z,u)=some (s,n) at k
          cases k
          obtain ⟨j,u⟩ := (Bool.and_eq_true ..).mp cleanZ
          exact ⟨h,j,u,_,rfl,p⟩
    · contradiction
  · rintro ⟨h,g,z,q,rfl,p⟩
    exact ⟨s,h,by rw [if_pos ((Bool.and_eq_true ..).mpr ⟨g,z⟩),p];rfl⟩

theorem protectedAmount (r m a known permitted c ps t bad s n)
    (h : afterSale r m a known permitted (some c) ps t bad = some (s,n)) (pos : 0<n) :
    m.date.through t=true ∧ permitted=true ∧ s.acquired.terms.due.day < t.day ∧
      n ≤ c.cap ∧ n + Dogma.volume s.acquired.b t ps ≤ min r.b.units a.quantity := by
  obtain ⟨⟨_,atT,_,_,_,_,_,ok,_,sh,_⟩,_,_,q,p,v⟩ := (sale_iff ..).mp h
  have amt : s.acquired.b.units = min r.b.units a.quantity := by rw [sh]; rfl
  have facts := (responsible m c s.acquired.b.units q s.acquired.terms.due.day t.day bad).mp ⟨n,v,pos⟩
  obtain ⟨u,w⟩ := capLimit _ _ _ _ _ _ _ _ v
  have eq := (received_iff ..).mpr p
  exact ⟨atT,ok,facts.2.2.2.1,u,by omega⟩
theorem titleOfCover (r m a known ok c ps t bad s n)
    (h : afterSale r m a known ok (some c) ps t bad = some (s,n)) :
    c.deal=m.deal ∧ c.transfer=m.id ∧ c.secured=m.key ∧ r.b.object=.money c.currency ∧
      r.b.source=c.source ∧ r.b.basis=c.basis ∧ c.surety=m.old ∧ c.forWhom=m.debtor ∧ c.owedTo=m.next ∧ c.effective=true := by
  obtain ⟨_,_,cur,q,_,v⟩ := (sale_iff ..).mp h
  have b : bound m c=true := by
    cases w : bound m c
    · simp [secure,w] at v
    · rfl
  obtain ⟨u,g,y,z,k,j,w⟩ := show c.surety=m.old ∧ c.forWhom=m.debtor ∧ c.owedTo=m.next ∧
        c.secured=m.key ∧ c.deal=m.deal ∧ c.transfer=m.id ∧ c.effective=true by
    simpa [bound,and_assoc] using b
  obtain ⟨currency,x,a⟩ := (forDebt_iff ..).mp cur c rfl
  exact ⟨k,j,z,currency,x,a,u,g,y,w⟩

end Dogma.Cession.Warranty
