import Dogma.LossSeveralAmount





set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.BurdenSeveral.Calibrated
open External External.Schedule ShareBack Fraction Insolvent
open LossFinding (Sources Division Distribution)
open Expense (duty names)
open Finding (Position recorded request result)

structure Record where
  facts : Sources
  ticks : Nat
  internalUnit : Nat
  confirmed : Evidence
  deriving DecidableEq, Repr

def apart (r : Position) (u : Moment) :=
  let x := (termsAt r u).x
  (External.wires x).all (fun w => w.what.units == 0 ||
    !internal (duty r) .payers w.what.giver w.what.recipient) &&
  r.internal.all (fun e => decide (e.uid ∉ External.ids x) &&
    (!e.time.through u || Passive.event (origin r).b e == none))

def DistinctBooks (r : Position) (u : Moment) :=
  (∀ w∈External.wires (termsAt r u).x, w.what.units=0 ∨
    internal (duty r) .payers w.what.giver w.what.recipient=false) ∧
  ∀ e∈r.internal, e.uid ∉ External.ids (termsAt r u).x ∧
    (e.time.through u=false ∨ Passive.event (origin r).b e=none)

theorem agreement (a : Dossier) :
    apart a.r a.cut = separateBooks a ∧ (DistinctBooks a.r a.cut ↔ Separate a) :=
  ⟨rfl,Iff.rfl⟩

def secured (r : Position) (u : Moment) (s : Record) :=
  apart r u && (r.internal.all fun e => decide (e.uid ∉ External.ids r.x)) &&
  r.x.c.scale==s.ticks && s.internalUnit==1 && s.confirmed==.yes

def Secured (r : Position) (u : Moment) (s : Record) :=
  DistinctBooks r u ∧ (∀ e ∈ r.internal, e.uid ∉ External.ids r.x) ∧
  r.x.c.scale=s.ticks ∧ s.internalUnit=1 ∧ s.confirmed=.yes

theorem secured_iff (r u s) : secured r u s=true ↔ Secured r u s := by
  have a : apart r u=true ↔ DistinctBooks r u := by
    simp only [apart,DistinctBooks,List.all_eq_true,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  simp only [secured,Secured,Bool.and_eq_true,a,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,and_assoc]

def entries (r : Position) (t u : Moment) :=
  Portions.confirmed r && !Active.wholeThing (External.group r.x.c) &&
    decide (0<r.x.c.scale) && r.x.asOf.earlier t && t.through u &&
    (r.x.cash.all fun e => e.time.through r.x.asOf) &&
    (r.internal.all fun e => r.x.asOf.earlier e.time && Passive.event (origin r).b e == none) &&
    (r.signatures.all fun a => !Expense.active (termsAt r u) a.deed)

structure Entries (r : Position) (t u : Moment) : Prop where
  payer : Portions.SolePayer r
  divisible : Active.wholeThing (External.group r.x.c) = false
  units : 0<r.x.c.scale
  prior : r.x.asOf.earlier t=true
  cut : t.through u=true
  closed : ∀ e ∈ r.x.cash, e.time.through r.x.asOf=true
  returns : ∀ e ∈ r.internal, r.x.asOf.earlier e.time=true ∧ Passive.event (origin r).b e = none
  ordinary : ∀ d, ¬ Expense.Applies (termsAt r u) d

theorem entries_iff (r t u) : entries r t u = true ↔ Entries r t u := by
  have later : (r.signatures.all fun a => !Expense.active (termsAt r u) a.deed)=true ↔
      ∀ d, ¬Expense.Applies (termsAt r u) d := by
    simp only [List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expense.applicable]
    exact ⟨fun h d g =>
      let ⟨a,m,s⟩ := Expense.signed _ _ g
      h a m (s.symm ▸ g),fun h a _ => h a.deed⟩
  simp only [entries,Bool.and_eq_true,Portions.confirmed_iff,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq,
    later,List.all_eq_true,and_assoc]
  exact ⟨fun ⟨p,d,k,c,y,w,j,l⟩ => ⟨p,d,k,c,y,w,j,l⟩,
    fun h => ⟨h.payer,h.divisible,h.units,h.prior,h.cut,h.closed,h.returns,h.ordinary⟩⟩



def recordsEq (x y : Entry) (ys : List Passive.Step) :=
  x.b==y.b && x.payer==y.payer && x.t==y.t && x.steps==ys && x.expense==y.expense &&
    x.terms==y.terms
theorem recordsEq_iff (x y ys) : recordsEq x y ys=true ↔ x={y with steps:=ys} := by
  cases x; cases y
  simp only [recordsEq,Bool.and_eq_true,beq_iff_eq,Entry.mk.injEq,and_assoc]

def checkBook (r : LossFinding.Request) (s : LossFinding.Sources) :=
  let l := s.ledger
  recordsEq l.record r.origin r.origin.steps && l.asOf == r.cut && l.asOf.through l.known &&
  l.known.through s.seen && l.authentic == .yes && l.complete == .yes &&
  l.noOtherTerms == .yes && r.origin.steps.all (fun e => e.time.through r.cut)

theorem book_iff (r s) : checkBook r s=true ↔ LossFinding.Verified r s := by
  have g (x y : Entry) : recordsEq x y y.steps=true ↔ x=y := recordsEq_iff x y y.steps
  simp only [checkBook,Bool.and_eq_true,g,beq_iff_eq,and_assoc,List.all_eq_true]
  exact ⟨fun ⟨a,b,c,d,e,f,h,k⟩ => ⟨a,b,c,d,e,f,h,k⟩,
    fun h => ⟨h.same,h.date,h.issued,h.visible,h.genuine,h.complete,h.normal,h.bounded⟩⟩

theorem book_agrees (r s) : checkBook r s=LossFinding.verified r s := by
  apply Bool.eq_iff_iff.mpr
  rw [book_iff,LossFinding.verified_iff]



def checkNotice (m : LossFinding.Reading) (a : LossFinding.Request)
    (seen : Moment) (w : LossFinding.Notice) :=
  w.asOf == a.point && w.known.through seen && w.asOf.through w.known &&
    w.against == a.debtor && w.authentic == .yes && w.title == .recourse &&
    LossFinding.sufficient m w.fact && recordsEq w.history a.origin (Trace.snapshot a.origin.steps a.origin.b.file.deal a.point)

def accepted (m : LossFinding.Reading) (a : LossFinding.Request) (s : Sources) :=
  match s.notice with
  | none => false
  | some w => checkNotice m a s.seen w

theorem notice_iff (m a t w) : checkNotice m a t w=true ↔ LossFinding.Attests m a t w := by
  simp only [checkNotice,recordsEq_iff,LossFinding.sufficient,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨d,f,e,b,g,c,h,j⟩ => ⟨j,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.date,h.visible,h.issued,h.debtor,h.authentic,h.title,h.fact,h.history⟩⟩

theorem accepted_iff (m a s) : accepted m a s=true ↔
    ∃ w, s.notice=some w ∧ LossFinding.Attests m a s.seen w := by
  cases h : s.notice <;> simp [accepted,h,notice_iff]

theorem equivalent (m a s) : accepted m a s = LossFinding.confirmed m a s := by
  apply Bool.eq_iff_iff.mpr
  rw [accepted_iff,LossFinding.confirmed_iff]

def ready (m : LossFinding.Reading) (r : Position) (p : Person) (t u : Moment) (s : Record) :=
  let a := request r p t u
  secured r u s && entries r t u && Trace.ordered a.origin.steps && checkBook a s.facts &&
    accepted m a s.facts && decide (p ∈ names r) && p != r.payer &&
    LossFinding.returned a == LossFinding.prior a p &&
    decide (LossFinding.returned a * LossFinding.num a < LossFinding.face a)

structure Grounds (m : LossFinding.Reading) (r : Position) (p : Person) (t u : Moment) (s : Record) : Prop where
  boundary : Secured r u s
  basis : Entries r t u
  trace : Trace.Admissible (request r p t u).origin.steps
  ledger : LossFinding.Verified (request r p t u) s.facts
  finding : ∃ w, s.facts.notice = some w ∧ LossFinding.Attests m (request r p t u) s.facts.seen w
  member : p ∈ names r
  other : p ≠ r.payer
  stable : LossFinding.returned (request r p t u) = LossFinding.prior (request r p t u) p
  short : LossFinding.returned (request r p t u) * (names r).length < (duty r).face

theorem ready_iff (m r p t u s) : ready m r p t u s = true ↔ Grounds m r p t u s := by
  simp only [ready,Bool.and_eq_true,secured_iff,entries_iff,Trace.ordered_iff,book_iff,
    accepted_iff,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,o,l,f,h,i,w,y⟩ => ⟨a,b,o,l,f,h,i,w,y⟩,
    fun h => ⟨h.boundary,h.basis,h.trace,h.ledger,h.finding,h.member,h.other,h.stable,h.short⟩⟩

theorem readings (r p t u s) :
    Grounds .definitive r p t u s ↔ Grounds .onDate r p t u s ∧
      ∃ w, s.facts.notice = some w ∧ w.fact = .finalUnpaid := by
  constructor
  · intro h
    obtain ⟨w,a,g⟩ := h.finding
    have j := g.fact.resolve_right (by simp)
    exact ⟨{h with finding:=⟨w,a,{g with fact:=.inl j}⟩},w,a,j⟩
  rintro ⟨h,w,y,j⟩
  obtain ⟨v,d,z⟩ := h.finding
  cases Option.some.inj (y.symm.trans d)
  exact {h with finding:=⟨w,y,{z with fact:=.inl j}⟩}

theorem payment {m r p t u s} (h : Grounds m r p t u s) :
    (∃ z, World r.x z) ∧
    ∀ i k, External.about r.x.c i k=true →
      External.Schedule.balance r.x i k=some 0 ∧
      watch r.x i k (Portion.payer r.payer)=some
       (if External.toAll r.x.c then Expense.size r else Portions.due r k) :=
  ⟨(Portions.joint h.basis.payer).2.2.2,Portions.release h.basis.payer⟩

theorem sameReceipts {r t u} (h : Entries r t u) (p q v) :
    receivedBack (request r p t u).origin v q = receivedBack (origin r) v q := by
  unfold receivedBack
  change repaid (duty r) r.payer q r.x.asOf v (r.x.cash.map recorded ++ r.internal) = _
  have zero (xs : List Active.Wire) (done : ∀ e ∈ xs, e.time.through r.x.asOf = true) :
      repaid (duty r) r.payer q r.x.asOf v (xs.map recorded ++ r.internal) =
        repaid (duty r) r.payer q r.x.asOf v r.internal := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      have earlier := done e (.head _)
      have no : r.x.asOf.earlier e.time = false := by
        rw [Bool.eq_false_iff,Ne,Moment.before_iff]
        rw [Moment.through_iff] at earlier
        omega
      rw [List.map_cons,List.cons_append,repaid,ih (fun x g => done x (.tail _ g))]
      simp [recorded,ShareBack.contribution,no]
  exact zero _ h.closed


theorem noAlias {m r p t u s} (h : Grounds m r p t u s)
    {e} (g : e ∈ r.internal) :
    e.uid ∉ External.ids r.x ∧ e.uid ∉ External.ids (termsAt r u).x :=
  ⟨h.boundary.2.1 _ g,(h.boundary.1.2 _ g).1⟩

theorem oldData (m r p t u s) (unit : r.x.c.scale=1) :
    Grounds m r p t u s ↔ Secured r u s ∧ Finding.Grounds m r p t u s.facts := by
  constructor
  · intro h
    obtain ⟨a,b,_,c,d,e,f,g⟩ := h.basis
    exact ⟨h.boundary,⟨a,b,unit,c,d,e,f,g⟩,h.trace,h.ledger,h.finding,h.member,h.other,
      h.stable,h.short⟩
  · rintro ⟨l,h⟩
    obtain ⟨a,b,_,c,d,e,f,g⟩ := h.basis
    exact ⟨l,⟨a,b,by omega,c,d,e,f,g⟩,h.trace,h.ledger,h.finding,h.member,h.other,
      h.stable,h.short⟩

end Dogma.Plural.BurdenSeveral.Calibrated
