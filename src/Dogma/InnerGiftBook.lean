import Dogma.InnerGiftRights




set_option autoImplicit false
namespace Dogma.InnerGift
open Replacement

structure Book where
  principal : Bond
  inside : Option Instalments.Case
  history : List (Item Delivery) := []
  deriving Repr, DecidableEq



inductive Reason where
  | directed (instruction : Item Actor.Order) (credit : DebtCredit)
  | independent (credit : DebtCredit)
  | gift (document : Inner.GiftRecord)
  | other
  deriving Repr, DecidableEq

structure Request where
  f : Facts
  receipt : Item Delivery
  reason : Reason
  cut : Moment
  parties : Foreign.Reading
  benefit : Benefit.Meaning
  limits : Limits
  terms : Attributes
  deriving Repr, DecidableEq



def asInside (f : Facts) (d : DebtCredit) : Item Delivery :=
  ⟨f.act.uid,d.against.deal,f.act.time,
    ⟨d.against.key,f.person,f.bond.debtor,f.act.what.object,d.amount⟩⟩

def debitOK (b : Book) (f : Facts) (d : DebtCredit) :=
  f.own==some d && f.gift.isNone && b.inside.any fun c =>
    c.debt==d.against && Instalments.admissible c (asInside f d)

def Debit (b : Book) (f : Facts) (d : DebtCredit) :=
  f.own=some d ∧ f.gift=none ∧ ∃ c, b.inside=some c ∧ c.debt=d.against ∧
    ((Qualifies c.debt (asInside f d) ∧ d.amount=c.debt.units) ∨
     Instalments.Divisible c (asInside f d))

theorem debit_iff (b f d) : debitOK b f d=true ↔ Debit b f d := by
  cases a : b.inside <;> cases g : f.gift <;>
    simp [debitOK, Debit, a, g, Option.any, Instalments.admissible_iff, and_assoc]
  exact fun _ _ => Iff.rfl

def supported (b : Book) (f : Facts) : Reason → Bool
  | .directed z d => debitOK b f d && decide (z ∈ f.t.frame.directions) &&
      Actor.instructs f.bond f.act z
  | .independent d => debitOK b f d && !f.t.frame.assigned
  | .gift w => binds f w
  | .other => f.own.isNone && f.gift.isNone

def Support (b : Book) (f : Facts) : Reason → Prop
  | .directed z d => Debit b f d ∧ z ∈ f.t.frame.directions ∧ Actor.Instruction f.bond f.act z
  | .independent d => Debit b f d ∧ ¬ Actor.Commissioned f.t.frame
  | .gift w => Bound f w
  | .other => f.own=none ∧ f.gift=none

theorem support_iff (b f r) : supported b f r=true ↔ Support b f r := by
  cases r with
  | other => cases a : f.own <;> cases g : f.gift <;> simp [supported,Support,a,g]
  | _ => simp [supported,Support,debit_iff,Actor.instructions_iff,← Actor.assigned_iff,
              binds_iff,and_assoc]



def different (b : Book) :=
  b.inside.all fun c => address c.debt != address b.principal

def Distinct (b : Book) := ∀ c, b.inside=some c → address c.debt≠address b.principal

theorem different_iff (b) : different b=true ↔ Distinct b := by
  cases a : b.inside <;> simp [different,Distinct,a,Option.all]

def ready (b : Book) (q : Request) :=
  different b && b.principal==q.f.bond && q.receipt==q.f.act && q.f.act.time.through q.cut &&
  Trace.ordered (b.history ++ [q.f.act]) &&
  EventKeys.disjoint b.history (Actor.opened q.f.t.frame) &&
  clear q.f && Benefit.agrees q.benefit q.f && supported b q.f q.reason

structure Ready (b : Book) (q : Request) : Prop where
  positions : Distinct b
  debt : b.principal=q.f.bond
  receipt : q.receipt=q.f.act
  seen : q.f.act.time.through q.cut=true
  history : Trace.Admissible (b.history ++ [q.f.act])
  distinct : ∀ e ∈ b.history, ∀ z ∈ Actor.opened q.f.t.frame, e.uid≠z.uid
  valid : Clear q.f
  benefit : Benefit.Compatible q.benefit q.f
  support : Support b q.f q.reason

theorem ready_iff (b q) : ready b q=true ↔ Ready b q := by
  simp only [ready,Bool.and_eq_true,different_iff,beq_iff_eq,Trace.ordered_iff,EventKeys.disjoint_iff,
    clear_iff,Benefit.agrees_iff,support_iff,and_assoc]
  exact ⟨fun ⟨p,a,r,s,h,d,v,e,m⟩ => ⟨p,a,r,s,h,d,v,e,m⟩,
    fun h => ⟨h.positions,h.debt,h.receipt,h.seen,h.history,h.distinct,h.valid,h.benefit,h.support⟩⟩

theorem internalSource (b q d) (h : Ready b q) (g : q.f.own=some d) :
    Debit b q.f d ∧ ((∃ z, q.reason=.directed z d ∧ z ∈ q.f.t.frame.directions ∧
      Actor.Instruction q.f.bond q.f.act z) ∨
      q.reason=.independent d ∧ ¬ Actor.Commissioned q.f.t.frame) := by
  have a := h.support
  cases e : q.reason with
  | directed z y =>
    rw [e,Support] at a
    obtain rfl := Option.some.inj (g.symm.trans a.1.1)
    exact ⟨a.1,.inl ⟨z,rfl,a.2⟩⟩
  | independent y =>
    rw [e,Support] at a
    obtain rfl := Option.some.inj (g.symm.trans a.1.1)
    exact ⟨a.1,.inr ⟨rfl,a.2⟩⟩
  | gift w =>
    rw [e,Support] at a
    have n := (giftOnly _ _ h.valid a.2.2.2.2).2.2.1
    rw [g] at n
    contradiction
  | other => simp [e,Support,g] at a

theorem directed (b q z d) (h : Ready b q) (u : q.reason=.directed z d) :
    q.f.own=some d ∧ Actor.Commissioned q.f.t.frame ∧
    z.uid≠q.f.act.uid ∧ z.time.earlier q.f.act.time=true ∧
    (z.what.internalDeal,z.what.internalKey)=address d.against ∧
    (∀ w ∈ q.f.t.frame.directions, Actor.Instruction q.f.bond q.f.act w →
      (w.what.internalDeal,w.what.internalKey)=address d.against) ∧
    (Foreign.must q.parties q.f.t=true ↔ Foreign.Proper q.f.t) := by
  have s := h.support
  rw [u,Support] at s
  obtain ⟨a,m,i⟩ := s
  have ok : Actor.Commissioned q.f.t.frame :=
    ⟨h.valid.2.2.2.2.2.2.2.2,z,m,i⟩
  have t := (h.valid.2.2.1 d a.1).1 ok
  obtain ⟨v,y,j,k⟩ := t.2 z m i
  refine ⟨a.1,ok,v,y,Prod.ext j k,?_,Foreign.Commission.assigned _ _ ok⟩
  intro w e r
  obtain ⟨_,_,p,l⟩ := t.2 w e r
  exact Prod.ext p l

def face (b : Book) := (b.inside.map (fun c => c.debt.units)).getD 0
def debit (f : Facts) := (f.own.map DebtCredit.amount).getD 0

theorem withinBook (b q) (h : Ready b q) :
    0<q.f.paid ∧ q.f.paid≤b.principal.units ∧ debit q.f ≤ face b ∧
    debit q.f + q.f.otherCompensation ≤ q.f.paid := by
  rw [h.debt]
  have p := paid_bounds _ h.valid.1
  refine ⟨p.1,p.2,?_,coverBound _ h.valid⟩
  unfold debit face
  cases g : q.f.own with
  | none => exact Nat.zero_le _
  | some d =>
    obtain ⟨_,_,c,r,u,_⟩ := (internalSource _ _ _ h g).1
    simp only [r,Option.map,Option.getD,u]
    exact (charged _ _ h.valid g).2.1



def balances (b : Book) (f : Facts) (n m : Nat) : Book :=
  ⟨{b.principal with units:=n},
    b.inside.map (fun c => {c with debt:={c.debt with units:=m}}), b.history++[f.act]⟩

def post (b : Book) (f : Facts) :=
  balances b f (b.principal.units-f.paid) (face b-debit f)

def Posted (b : Book) (f : Facts) (a : Book) :=
  ∃ n m, n+f.paid=b.principal.units ∧ m+debit f=face b ∧ a=balances b f n m

theorem post_iff (b q a) (h : Ready b q) : post b q.f=a ↔ Posted b q.f a := by
  obtain ⟨_,p,c,_⟩ := withinBook b q h
  constructor
  · rintro rfl
    exact ⟨_,_,Nat.sub_add_cancel p,Nat.sub_add_cancel c,rfl⟩
  rintro ⟨n,m,u,v,rfl⟩
  have s : b.principal.units-q.f.paid=n := by omega
  have k : face b-debit q.f=m := by omega
  rw [post,s,k]

structure Result where
  after : Book
  required : Bool
  quotation : Benefit.Statement
  explanation : Benefit.Statement
  deriving Repr, DecidableEq




def step (b : Book) (q : Request) : Option Result :=
  if ready b q then
    some ⟨post b q.f,Foreign.must q.parties q.f.t,
      statement .quotation q.f q.limits q.terms,statement .explanation q.f q.limits q.terms⟩
  else none

def Outcome (b : Book) (q : Request) (z : Result) :=
  Ready b q ∧ Posted b q.f z.after ∧
  (z.required=true ↔ Foreign.Proper q.f.t ∧ ∃ a, Foreign.Cause q.parties q.f.t a) ∧
  Quoted q.f q.limits q.terms z.quotation ∧ Explained q.f q.limits q.terms z.explanation

theorem step_iff (b q z) : step b q=some z ↔ Outcome b q z := by
  unfold step
  split
  · next a =>
    have h := (ready_iff b q).mp a
    cases z
    simp only [Option.some.injEq,Result.mk.injEq,Outcome,and_iff_right h,
      post_iff b q _ h,quoted_iff _ _ _ _ h.valid,explained_iff _ _ _ _ h.valid,
      ← Foreign.required_iff]
    have eq (x y : Bool) : x=y ↔ (y=true ↔ x=true) := by cases x <;> cases y <;> decide
    exact and_congr_right fun _ => and_congr_left fun _ => eq _ _
  · next a => simp [Outcome,← ready_iff,a]

theorem rejected (b q) : step b q=none ↔ ¬Ready b q := by
  simp [step,← ready_iff]

theorem numbers (b q z) (u : step b q=some z) :
    z.after.principal.units + q.f.paid=b.principal.units ∧
    face z.after + debit q.f=face b ∧ z.after.history=b.history++[q.f.act] ∧
    q.f.paid=q.receipt.what.units ∧
    z.after.principal.answer.against=q.f.bond.debtor ∧
    z.after.principal.answer.against≠q.f.person := by
  obtain ⟨h,⟨n,m,s,t,a⟩,_⟩ := (step_iff ..).mp u
  rw [a]
  refine ⟨s,?_,rfl,h.receipt.symm ▸ paid q.f h.valid.1,?_,?_⟩
  · cases k : b.inside with
    | none =>
      simp [face,k] at t
      simp [face,balances,k]
      omega
    | some c => simpa [face,balances,k] using t
  · change b.principal.debtor = _
    rw [h.debt]
  · change b.principal.debtor ≠ q.f.person
    rw [h.debt]
    exact Ne.symm h.valid.1.1.1

theorem both (b q z d) (u : step b q=some z) (g : q.f.own=some d) :
    internalBalance q.f=some (z.after.principal.units,face z.after) ∧
    z.after.inside.isSome=true ∧ face z.after+d.amount=d.against.units := by
  have h := ((step_iff ..).mp u).1
  obtain ⟨_,_,c,k,l,_⟩ := (internalSource _ _ _ h g).1
  obtain ⟨s,t,_⟩ := numbers b q z u
  rw [h.debt] at s
  simp only [debit,g,Option.map,Option.getD] at t
  have j : face b=d.against.units := by simp [face,k,l]
  rw [j] at t
  refine ⟨(pair_iff ..).mpr ⟨h.valid,d,g,s,t⟩,?_,t⟩
  obtain ⟨_,_,_,_,a⟩ := ((step_iff ..).mp u).2.1
  simp [a,balances,k]

theorem gift (b q z w) (u : step b q=some z) (r : q.reason=.gift w) :
    fulfills q.f w=true ∧ z.after.inside=b.inside ∧
    z.after.principal.units+w.payment.what.units=b.principal.units ∧
    z.quotation.right=.entitled w.payment.what.units ∧
    z.explanation=⟨.noTransfer,none⟩ := by
  obtain ⟨h,d,_,qv,ev⟩ := (step_iff ..).mp u
  have s := h.support
  rw [r,Support] at s
  have ok : fulfills q.f w=true :=
    (Bool.and_eq_true ..).mpr ⟨(binds_iff ..).mpr s,(clear_iff _).mpr h.valid⟩
  obtain ⟨g,_,_,a,e⟩ := release q.f w q.limits q.terms ok
  have m := (numbers b q z u).1
  have y := (post_iff _ _ _ h).mpr d
  rw [(giftAmount _ _ ok).2.2.1] at m
  refine ⟨ok,?_,m,?_,?_⟩
  · rw [← y]
    cases k : b.inside <;> simp [post,balances,debit,g,face,k]
  · rw [← (quoted_iff _ _ _ _ h.valid).mpr qv]
    exact a
  · exact ((explained_iff _ _ _ _ h.valid).mpr ev).symm.trans e

theorem fresh {xs : List (Item Delivery)} {a : Item Delivery}
    (h : Trace.Admissible (xs ++ [a])) :
    ∀ e ∈ xs, e.uid≠a.uid ∧ e.time.earlier a.time=true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h with
    | cons _ _ tail sep =>
      intro e m
      rcases List.mem_cons.mp m with rfl|mem
      · obtain ⟨d,u⟩ := sep a (Joint.append.mpr (.inr (by simp)))
        exact ⟨d,(Moment.before_iff ..).mpr u⟩
      exact ih tail e mem

theorem spent (b q e) (m : e ∈ b.history) (id : e.uid=q.f.act.uid) :
    step b q=none := (rejected ..).mpr fun h => (fresh h.history e m).1 id

inductive Later : Book → Book → Prop where
  | refl (b : Book) : Later b b
  | more {b c : Book} {q : Request} {z : Result} (past : Later b c)
      (now : step c q=some z) : Later b z.after

theorem preserve (b c) (h : Later b c) (e) (m : e ∈ b.history) : e ∈ c.history := by
  induction h with
  | refl => exact m
  | more _ k ih =>
    rw [(numbers _ _ _ k).2.2.1]
    exact Joint.append.mpr (.inl ih)



theorem noReplay (b q z c r) (u : step b q=some z) (k : Later z.after c)
    (id : r.f.act.uid=q.f.act.uid) : step c r=none := by
  apply spent _ _ q.f.act _ id.symm
  apply preserve _ _ k
  rw [(numbers _ _ _ u).2.2.1]
  exact Joint.append.mpr (.inr (by simp))

theorem once (b q z r) (u : step b q=some z) (id : r.f.act.uid=q.f.act.uid) :
    step z.after r=none := noReplay _ _ _ _ _ u (.refl _) id

theorem issued (b q z p) (u : step b q=some z) :
    (z.quotation.detail=some p ↔
      Follows q.limits q.f.bond q.f.paid ∧ q.terms.due=q.f.t.due ∧
      separate q.f.bond q.terms=true ∧ Basis q.f q.limits q.terms p) ∧
    (z.explanation.detail=some p ↔ Interest q.f ∧ z.quotation.detail=some p) := by
  obtain ⟨h,_,_,a,e⟩ := (step_iff ..).mp u
  rw [← (quoted_iff _ _ _ _ h.valid).mpr a,← (explained_iff _ _ _ _ h.valid).mpr e]
  exact ⟨byLaw _ _ _ _ h.valid,(authorIssue _ _ _ _ h.valid).trans
    (and_congr_right fun _ => (quoteIssue _ _ _ _ h.valid).symm)⟩

theorem conserved (b q z p) (u : step b q=some z)
    (a : z.quotation.detail=some p ∨ z.explanation.detail=some p) :
    p.remaining=z.after.principal.units ∧ p.acquired.units=q.receipt.what.units ∧
    z.after.principal.units + p.acquired.units=b.principal.units ∧
    p.acquired={b.principal with creditor:=q.f.person,units:=q.f.paid} ∧
    p.terms.due=q.f.t.due ∧ p.terms.interestTerms=q.terms.interestTerms ∧
    p.terms.security=related q.limits q.terms := by
  obtain ⟨h,_,_,w,_⟩ := (step_iff ..).mp u
  have r := a.elim id (fun x => (((issued b q z p u).2).mp x).2)
  obtain ⟨_,d,_,_,t,y,k,i,s⟩ := (w.2 p).mp r
  obtain ⟨x,_,_,v,_⟩ := numbers _ _ _ u
  rw [h.debt] at x ⊢
  rw [y]
  exact ⟨by omega,v,x,rfl,k.trans d,i,s⟩

theorem retained (b q z) (u : step b q=some z) (k : OldKeys q.f) :
    internalBalance q.f=Replacement.internalBalance q.f ∧
    z.quotation=⟨solution .quotation q.f,issue .quotation q.f q.limits q.terms⟩ ∧
    z.explanation=⟨solution .explanation q.f,issue .explanation q.f q.limits q.terms⟩ ∧
    z.quotation.detail=Cession.Third.transfer q.f q.limits q.terms q.f.act.uid := by
  obtain ⟨h,_,_,w,e⟩ := (step_iff ..).mp u
  have c := ((original _).mpr ⟨h.valid,k⟩).2.2
  rw [← (quoted_iff _ _ _ _ h.valid).mpr w,← (explained_iff _ _ _ _ h.valid).mpr e,
     oldAnswers _ _ _ _ c, oldAnswers _ _ _ _ c, Cession.Third.common]
  exact ⟨oldBalance _ h.valid.2.1 k,rfl,rfl,rfl⟩

theorem receipt (b q z) (u : step b q=some z) (place) :
    Foreign.taken q.f.t q.f.received=true ∧
    Instalments.actual (Foreign.parts q.f.t) ⟨q.f.t.frame.asDebtor,place,q.f.received⟩ q.cut =
      Foreign.residual q.f.t q.f.received ∧
    (Foreign.residual q.f.t q.f.received).openAmount=z.after.principal.units ∧
    (Foreign.residual q.f.t q.f.received).extra=0 := by
  have h := ((step_iff ..).mp u).1
  have a := (Foreign.receipt_iff ..).mpr h.valid.1
  rw [actual _ h.valid.1 h.valid.2.1,h.seen,if_pos rfl]
  have m := (numbers _ _ _ u).1
  rw [h.debt] at m
  refine ⟨a,rfl,?_,?_⟩
  · change q.f.bond.units-q.f.paid=z.after.principal.units
    omega
  · change q.f.paid-q.f.bond.units=0
    omega

theorem positions (b q z) (u : step b q=some z) :
    Distinct b ∧ Distinct z.after ∧ address z.after.principal=address b.principal ∧
    z.after.inside.map (fun c => address c.debt)=b.inside.map (fun c => address c.debt) := by
  obtain ⟨h,⟨n,m,_,_,r⟩,_⟩ := (step_iff ..).mp u
  rw [r]
  refine ⟨h.positions,?_,rfl,?_⟩
  · intro c g
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some'.mp g
    exact h.positions a e
  · cases k : b.inside <;> simp [balances,k,address]



theorem exhausted (b q z d) (u : step b q=some z) (g : q.f.own=some d)
    (all : d.amount=q.f.paid) :
    (z.after.principal.units=0 ∧ face z.after=0) ↔
      b.principal.units=q.f.paid ∧ d.against.units=q.f.paid := by
  have n := (numbers b q z u).1
  have y := (both b q z d u g).2.2
  omega



theorem issueExists (b q z) (u : step b q=some z) :
    (∃ p, z.quotation.detail=some p) ↔ Follows q.limits q.f.bond q.f.paid ∧
      q.terms.due=q.f.t.due ∧ separate q.f.bond q.terms=true := by
  obtain ⟨h,_,_,a,_⟩ := (step_iff ..).mp u
  constructor
  · rintro ⟨p,y⟩
    obtain ⟨l,t,k,_⟩ := (a.2 p).mp y
    exact ⟨l,t,k⟩
  rintro ⟨l,t,k⟩
  have cap := (paid_bounds _ h.valid.1).2
  exact ⟨_,(a.2 _).mpr ⟨l,t,k,(moved_iff _ _ _ _ _ cap).mp rfl⟩⟩

end Dogma.InnerGift
