import Dogma.LossRationalNet
import Dogma.LossFractionTable




set_option autoImplicit false
namespace Dogma.Plural.LossFinding
open ShareBack ShareBack.Fraction ShareBack.Fraction.Insolvent

structure Request where
  origin : Entry
  debtor : Person
  point : Moment
  cut : Moment
  deriving DecidableEq, Repr



structure Ledger where
  record : Entry
  asOf : Moment
  known : Moment
  authentic : Evidence
  complete : Evidence
  noOtherTerms : Evidence
  deriving DecidableEq, Repr

inductive Reading where
  | onDate
  | definitive
  deriving DecidableEq, Repr

inductive Fact where
  | silence
  | delay
  | unpaid
  | finalUnpaid
  | paid
  deriving DecidableEq, Repr




structure Notice where
  history : Entry
  against : Person
  title : Ground
  asOf : Moment
  known : Moment
  fact : Fact
  authentic : Evidence
  deriving DecidableEq, Repr

structure Sources where
  ledger : Ledger
  notice : Option Notice
  seen : Moment
  deriving DecidableEq, Repr

def prefixAt (r : Request) : Entry :=
  {r.origin with steps := Trace.snapshot r.origin.steps r.origin.b.file.deal r.point}

def sufficient (m : Reading) (v : Fact) :=
  v == .finalUnpaid || (m == .onDate && v == .unpaid)

def matchesFact (m : Reading) (r : Request) (s : Moment) (w : Notice) :=
  w.history == prefixAt r && w.against == r.debtor && w.title == .recourse &&
  w.asOf == r.point && w.asOf.through w.known && w.known.through s &&
  w.authentic == .yes && sufficient m w.fact

structure Attests (m : Reading) (r : Request) (s : Moment) (w : Notice) : Prop where
  history : w.history = prefixAt r
  debtor : w.against = r.debtor
  title : w.title = .recourse
  date : w.asOf = r.point
  issued : w.asOf.through w.known = true
  visible : w.known.through s = true
  authentic : w.authentic = .yes
  fact : w.fact = .finalUnpaid ∨ m = .onDate ∧ w.fact = .unpaid

theorem fact_iff (m r s w) : matchesFact m r s w = true ↔ Attests m r s w := by
  simp only [matchesFact,sufficient,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.history,h.debtor,h.title,h.date,h.issued,h.visible,h.authentic,h.fact⟩⟩

def confirmed (m : Reading) (r : Request) (s : Sources) :=
  match s.notice with
  | none => false
  | some w => matchesFact m r s.seen w

theorem confirmed_iff (m r s) : confirmed m r s = true ↔
    ∃ w, s.notice = some w ∧ Attests m r s.seen w := by
  cases h : s.notice <;> simp [confirmed,h,fact_iff]

def num (r : Request) := (ids r.origin).length
def face (r : Request) := r.origin.b.file.face
def prior (r : Request) (p : Person) := receivedBack r.origin r.point p
def back (r : Request) (p : Person) := receivedBack r.origin r.cut p
def returned (r : Request) := back r r.debtor
def plain (r : Request) := {r.origin with terms := Terms.ordinary}

def verified (r : Request) (s : Sources) :=
  let l := s.ledger
  l.record == r.origin && l.asOf == r.cut && l.asOf.through l.known &&
  l.known.through s.seen && l.authentic == .yes && l.complete == .yes &&
  l.noOtherTerms == .yes && r.origin.steps.all (fun e => e.time.through r.cut)

structure Verified (r : Request) (s : Sources) : Prop where
  same : s.ledger.record = r.origin
  date : s.ledger.asOf = r.cut
  issued : s.ledger.asOf.through s.ledger.known = true
  visible : s.ledger.known.through s.seen = true
  genuine : s.ledger.authentic = .yes
  complete : s.ledger.complete = .yes
  normal : s.ledger.noOtherTerms = .yes
  bounded : ∀ e ∈ r.origin.steps, e.time.through r.cut = true

theorem verified_iff (r s) : verified r s = true ↔ Verified r s := by
  simp only [verified,Bool.and_eq_true,beq_iff_eq,and_assoc,List.all_eq_true]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.same,h.date,h.issued,h.visible,h.genuine,h.complete,h.normal,h.bounded⟩⟩




def opened (r : Request) (s : Sources) :=
  effective r.origin.b.file r.origin.payer r.cut r.origin.terms == some .ordinary &&
  (Cash.inspect (plain r) s.ledger.complete []).isSome &&
  Passive.received r.origin.b r.origin.steps == face r

structure Opening (r : Request) (s : Sources) : Prop where
  terms : effective r.origin.b.file r.origin.payer r.cut r.origin.terms = some .ordinary
  basis : Basis (plain r)
  money : ∃ k, r.origin.b.file.object = .money k
  complete : s.ledger.complete = .yes
  clean : ∀ e ∈ r.origin.steps, Contract.insideTransfer r.origin.b.file r.origin.t e = false
  exactPaid : Passive.received r.origin.b r.origin.steps = face r

theorem opened_iff (r s) : opened r s = true ↔ Opening r s := by
  simp only [opened,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,Cash.money]
  constructor
  · rintro ⟨⟨a,_,b,c,d,_,f,_⟩,g⟩
    exact ⟨a,b,c,d,f,g⟩
  intro h
  exact ⟨⟨h.terms,_,h.basis,h.money,h.complete,by simp,h.clean,rfl⟩,h.exactPaid⟩

def ready (m : Reading) (r : Request) (s : Sources) :=
  verified r s && confirmed m r s && opened r s &&
  r.origin.t.earlier r.point && r.point.through r.cut &&
  decide (r.debtor ∈ ids r.origin) && r.debtor != r.origin.payer &&
  returned r == prior r r.debtor && decide (returned r * num r < face r)

structure Grounds (m : Reading) (r : Request) (s : Sources) : Prop where
  ledger : Verified r s
  finding : ∃ w, s.notice = some w ∧ Attests m r s.seen w
  opening : Opening r s
  later : r.origin.t.earlier r.point = true
  byCut : r.point.through r.cut = true
  member : r.debtor ∈ ids r.origin
  other : r.debtor ≠ r.origin.payer
  stable : returned r = prior r r.debtor
  short : returned r * num r < face r

theorem ready_iff (m r s) : ready m r s = true ↔ Grounds m r s := by
  simp only [ready,Bool.and_eq_true,verified_iff,confirmed_iff,opened_iff,
    decide_eq_true_eq,bne_iff_ne,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,
    fun h => ⟨h.ledger,h.finding,h.opening,h.later,h.byCut,h.member,h.other,h.stable,h.short⟩⟩

theorem readings (r s) : Grounds .definitive r s ↔
    Grounds .onDate r s ∧ ∃ w, s.notice = some w ∧ w.fact = .finalUnpaid := by
  constructor
  · intro h
    obtain ⟨w,n,a⟩ := h.finding
    have v := a.fact.resolve_right (by simp)
    exact ⟨{h with finding := ⟨w,n,{a with fact := .inl v}⟩},w,n,v⟩
  rintro ⟨h,w,n,v⟩
  obtain ⟨y,k,a⟩ := h.finding
  cases Option.some.inj (k.symm.trans n)
  exact {h with finding := ⟨_,k,{a with fact := .inl v}⟩}



theorem fixed {m m' r r' s} (h : Grounds m r s) (k : Grounds m' r' s) : r = r' := by
  obtain ⟨w,a,b⟩ := h.finding
  obtain ⟨z,c,d⟩ := k.finding
  cases Option.some.inj (a.symm.trans c)
  cases r
  cases r'
  exact (Request.mk.injEq ..).mpr ⟨h.ledger.same.symm.trans k.ledger.same,
    b.debtor.symm.trans d.debtor,b.date.symm.trans d.date,h.ledger.date.symm.trans k.ledger.date⟩



def failureOf (r : Request) : Failure := ⟨r.debtor,returned r,true⟩

theorem good {m r s} (h : Grounds m r s) : Risk.Good (plain r) (failureOf r) :=
  ⟨h.opening.basis,rfl,rfl,h.member,h.other,Nat.le_of_lt h.short⟩

theorem initialDebt {m r s} (h : Grounds m r s) :
    initial (plain r) r.debtor = some (share r.origin) ∧
    initial (plain r) r.origin.payer = none ∧
    Passive.Ready r.origin.b ∧ r.origin.expense = .yes ∧
    Trace.Admissible r.origin.steps := by
  obtain ⟨a,b,_,_,_,e,_⟩ := h.opening.basis
  exact ⟨(othersOnly ..).mpr ⟨h.opening.basis,h.member,h.other,rfl,rfl⟩,
    (own _ h.opening.basis).2,b,e,a⟩



theorem fromLedger {m r s} (h : Grounds m r s) (p : Person) :
    back r p = units (stream s.ledger.record s.ledger.asOf p s.ledger.record.steps) ∧
    prior r p = units (stream s.ledger.record r.point p s.ledger.record.steps) := by
  rw [h.ledger.same,h.ledger.date]
  exact ⟨(exactSum ..).symm,(exactSum ..).symm⟩

theorem posted {m r s p e} (h : Grounds m r s)
    (mem : e ∈ r.origin.steps) (pos : 0 < fromStep r.origin r.cut p e) :
    e ∈ s.ledger.record.steps ∧ e.deal = s.ledger.record.b.file.deal ∧
    e.what.which = s.ledger.record.b.file.key ∧
    e.what.act = .paid p r.origin.payer r.origin.b.file.object (fromStep r.origin r.cut p e) ∧
    r.origin.t.earlier e.time = true ∧ e.time.through r.cut = true ∧
    Passive.event r.origin.b e = none := by
  obtain ⟨a,b,c,d,f⟩ := actualSlip _ _ _ _ pos
  rw [h.ledger.same]
  exact ⟨mem,b,c,a,d,f,no_double _ _ _ _ _ _ (initialDebt h).2.2.1.1 pos⟩

theorem once {m r s p q e u} (h : Grounds m r s)
    (a : e ∈ r.origin.steps) (b : u ∈ r.origin.steps) (k : e.uid = u.uid)
    (v : 0 < fromStep r.origin r.cut p e) (w : 0 < fromStep r.origin r.cut q u) :
    e = u ∧ p = q := by
  have eq := Trace.unique_id (initialDebt h).2.2.2.2 a b k
  subst u
  exact ⟨rfl,(unique_account _ _ _ _ _ _ _ _ v w).2⟩

theorem snapshotPaid (f : Entry) (p : Person) (u t : Moment) (le : u.through t = true) :
    repaid f.b.file f.payer p f.t u (Trace.snapshot f.steps f.b.file.deal t) =
      receivedBack f u p := by
  unfold receivedBack Trace.snapshot
  generalize f.steps = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter,repaid]
    split
    · rw [repaid,ih]
    · rename_i out
      have zero : contribution f.b.file f.payer p f.t u e = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨_,d,_,_,v⟩ := actualSlip f u p e pos
        apply Bool.eq_false_iff.mp out
        simp only [Bool.and_eq_true,beq_iff_eq,d,true_and]
        simp only [Moment.through_iff] at v le ⊢
        omega
      rw [zero,Nat.zero_add,ih]



theorem noticePaid {m r s w} (h : Grounds m r s) (n : s.notice = some w) :
    w.title = .recourse ∧ w.against = r.debtor ∧ w.asOf = r.point ∧
    returned r = receivedBack w.history w.asOf w.against := by
  obtain ⟨y,k,a⟩ := h.finding
  cases Option.some.inj (k.symm.trans n)
  refine ⟨a.title,a.debtor,a.date,?_⟩
  rw [a.history,a.date,a.debtor,h.stable]
  exact (snapshotPaid _ _ _ _ (by simp [Moment.through])).symm

theorem fixedReturn {m m' r r' s s'} (h : Grounds m r s) (k : Grounds m' r' s')
    (e : s.notice = s'.notice) : r.debtor = r'.debtor ∧ r.point = r'.point ∧
    prefixAt r = prefixAt r' ∧ returned r = returned r' := by
  obtain ⟨w,a,b⟩ := h.finding
  obtain ⟨z,c,d⟩ := k.finding
  cases Option.some.inj (a.symm.trans (e.trans c))
  exact ⟨b.debtor.symm.trans d.debtor,b.date.symm.trans d.date,b.history.symm.trans d.history,
    (noticePaid h a).2.2.2.trans (noticePaid k c).2.2.2.symm⟩

theorem step_le (r : Request) (p : Person) (e : Passive.Step)
    (le : r.point.through r.cut = true) :
    fromStep r.origin r.point p e ≤ fromStep r.origin r.cut p e := by
  cases k : e.time.through r.point with
  | false => cases j : e.what.act <;> simp [fromStep,contribution,k,j]
  | true =>
    have next : e.time.through r.cut = true := by
      simp only [Moment.through_iff] at k le ⊢
      omega
    cases j : e.what.act <;> simp [fromStep,contribution,k,j,next]

theorem paid_le (r : Request) (p : Person) (le : r.point.through r.cut = true)
    (es : List Passive.Step) :
    repaid r.origin.b.file r.origin.payer p r.origin.t r.point es ≤
      repaid r.origin.b.file r.origin.payer p r.origin.t r.cut es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.add_le_add (step_le r p e le) ih

theorem inNotice {m r s w e} (h : Grounds m r s) (n : s.notice = some w)
    (mem : e ∈ r.origin.steps) (pos : 0 < fromStep r.origin r.cut r.debtor e) :
    e ∈ w.history.steps ∧ e.time.through r.point = true := by
  obtain ⟨y,k,a⟩ := h.finding
  cases Option.some.inj (k.symm.trans n)
  have stable := h.stable
  unfold returned back prior receivedBack at stable
  have row := mem
  generalize r.origin.steps = xs at stable mem
  have early : 0 < fromStep r.origin r.point r.debtor e := by
    induction xs with
    | nil => contradiction
    | cons u us ih =>
      rw [repaid,repaid] at stable
      have i := paid_le r r.debtor h.byCut us
      have j := step_le r r.debtor u h.byCut
      unfold fromStep at pos j ⊢
      rcases List.mem_cons.mp mem with same|rest
      · subst u
        omega
      · exact ih (by omega) rest
  obtain ⟨_,deal,_,_,t⟩ := actualSlip _ _ _ _ early
  rw [a.history]
  exact ⟨(Trace.snapshot_iff ..).mpr ⟨row,deal,(Moment.through_iff ..).mp t⟩,t⟩




theorem original {m r s} (h : Grounds m r s) :
    Basis r.origin ∧ initial r.origin r.debtor = some (share r.origin) ∧
    initial r.origin r.origin.payer = none := by
  have earlier : r.origin.t.earlier r.cut = true := by
    have a := h.later
    have b := h.byCut
    simp only [Moment.before_iff,Moment.through_iff] at a b ⊢
    omega
  have terms : effective r.origin.b.file r.origin.payer r.origin.t r.origin.terms =
      some .ordinary := by
    rw [ShareBack.default_iff]
    rcases (ShareBack.default_iff ..).mp h.opening.terms with o|⟨d,k,a,b,c,e,u⟩
    · exact .inl o
    refine .inr ⟨d,k,a,b,c,e,?_⟩
    apply Bool.eq_false_iff.mpr
    intro time
    apply Bool.eq_false_iff.mp u
    simp only [Moment.through_iff,Moment.before_iff] at time earlier ⊢
    omega
  obtain ⟨a,b,c,d,e,k,_⟩ := h.opening.basis
  have basis : Basis r.origin := ⟨a,b,c,d,e,k,terms⟩
  exact ⟨basis,(othersOnly ..).mpr ⟨basis,h.member,h.other,rfl,rfl⟩,(own _ basis).2⟩

theorem solePayer {m r s} (h : Grounds m r s) :
    let f := r.origin
    let es := Trace.snapshot f.steps f.b.file.deal f.t
    let z := Passive.process f.b (Passive.start f.b) es
    z.due = 0 ∧ byPerson f.payer z.credits = face r ∧
    sum (others f.payer z.credits) = 0 ∧
    f.b.file.group.holders.others = [] ∧ Many.Distinct (ids f) := by
  obtain ⟨_,ok,mem,full,one,_,_⟩ := (original h).1
  have k := (single_iff r.origin.b (Trace.snapshot r.origin.steps r.origin.b.file.deal r.origin.t)
    r.origin.payer).mpr ⟨ok,mem,full,one⟩
  simp only [single,Bool.and_eq_true,beq_iff_eq] at k
  exact ⟨k.1.2,k.2,one,ok.2.2.2.1,ok.1.1⟩

end Dogma.Plural.LossFinding
