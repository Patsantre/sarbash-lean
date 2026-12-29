import Dogma.BurdenPortionsSource
import Dogma.LossFindingAmounts




set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.BurdenSeveral.Finding
open External External.Schedule ShareBack Fraction Insolvent
open LossFinding (Sources)
open Expense (duty names)
abbrev Position := Expense.Request

def recorded (w : Active.Wire) : Passive.Step :=
  ⟨w.uid,w.deal,w.time,⟨w.what.forKey,
    .paid w.what.giver w.what.recipient w.what.object w.what.units⟩⟩

def request (r : Position) (p : Person) (t u : Moment) : LossFinding.Request :=
  ⟨{origin r with steps:=r.x.cash.map recorded ++ r.internal},p,t,u⟩

theorem oneFile (r p t u) :
    let a := request r p t u
    a.origin.b.file = duty r ∧ a.origin.payer = r.payer ∧ a.origin.t = r.x.asOf ∧
    a.origin.steps = r.x.cash.map recorded ++ r.internal ∧ a.debtor = p ∧
    a.point=t ∧ a.cut=u := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def entries (r : Position) (t u : Moment) :=
  Portions.confirmed r && !Active.wholeThing (External.group r.x.c) &&
    r.x.c.scale == 1 && r.x.asOf.earlier t && t.through u &&
    (r.x.cash.all fun e => e.time.through r.x.asOf) &&
    (r.internal.all fun e => r.x.asOf.earlier e.time && Passive.event (origin r).b e == none) &&
    (r.signatures.all fun a => !Expense.active (termsAt r u) a.deed)

structure Entries (r : Position) (t u : Moment) : Prop where
  payer : Portions.SolePayer r
  divisible : Active.wholeThing (External.group r.x.c) = false
  units : r.x.c.scale=1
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
  simp only [entries,Bool.and_eq_true,Portions.confirmed_iff,Bool.not_eq_true',beq_iff_eq,
    later,List.all_eq_true,and_assoc]
  exact ⟨fun ⟨p,d,k,c,y,w,j,l⟩ => ⟨p,d,k,c,y,w,j,l⟩,
    fun h => ⟨h.payer,h.divisible,h.units,h.prior,h.cut,h.closed,h.returns,h.ordinary⟩⟩

def ready (m : LossFinding.Reading) (r : Position) (p : Person) (t u : Moment) (s : Sources) :=
  let a := request r p t u
  entries r t u && Trace.ordered a.origin.steps && LossFinding.verified a s &&
    LossFinding.confirmed m a s && decide (p ∈ names r) && p != r.payer &&
    LossFinding.returned a == LossFinding.prior a p &&
    decide (LossFinding.returned a * LossFinding.num a < LossFinding.face a)

structure Grounds (m : LossFinding.Reading) (r : Position) (p : Person) (t u : Moment) (s : Sources) : Prop where
  basis : Entries r t u
  trace : Trace.Admissible (request r p t u).origin.steps
  ledger : LossFinding.Verified (request r p t u) s
  finding : ∃ w, s.notice = some w ∧ LossFinding.Attests m (request r p t u) s.seen w
  member : p ∈ names r
  other : p ≠ r.payer
  stable : LossFinding.returned (request r p t u) = LossFinding.prior (request r p t u) p
  short : LossFinding.returned (request r p t u) * (names r).length < (duty r).face

theorem ready_iff (m r p t u s) : ready m r p t u s = true ↔ Grounds m r p t u s := by
  simp only [ready,Bool.and_eq_true,entries_iff,Trace.ordered_iff,LossFinding.verified_iff,
    LossFinding.confirmed_iff,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨b,o,l,f,h,i,w,y⟩ => ⟨b,o,l,f,h,i,w,y⟩,
    fun h => ⟨h.basis,h.trace,h.ledger,h.finding,h.member,h.other,h.stable,h.short⟩⟩

theorem readings (r p t u s) :
    Grounds .definitive r p t u s ↔ Grounds .onDate r p t u s ∧
      ∃ w, s.notice = some w ∧ w.fact = .finalUnpaid := by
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

end Dogma.Plural.BurdenSeveral.Finding
