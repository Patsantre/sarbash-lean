import Dogma.InterestShareDefence
set_option autoImplicit false
namespace Dogma.Cession.InterestShare
open Mail Defence


structure Pair where
  former : Nat
  buyer : Nat
  deriving Repr, DecidableEq

def Pair.total (x : Pair) := x.former+x.buyer

def weights (s : Share) (v : Terms) (b : Base) : Pair :=
  match v.past.getD (if s.prior.b.units=0 then .sold else .kept) with
  | .kept => ⟨b.kept+b.intervening,b.sold⟩
  | .sold => ⟨b.kept,b.sold+b.intervening⟩

theorem weights_sum (s v b) : (weights s v b).total=b.total := by
  unfold weights
  split <;> simp only [Pair.total,Base.total] <;> omega

def distribute (go : Bool) (x y : Nat) : Pair :=
  if go then ⟨x,y⟩ else ⟨x+y,0⟩



def Distributed (go : Prop) (x y : Nat) (r : Pair) :=
  r.total=x+y ∧ (go → r.buyer=y) ∧ (¬go → r.former=x+y)

theorem distribute_iff (g : Bool) (p : Prop) (e : g=true ↔ p) (x y r) :
    distribute g x y=r ↔ Distributed p x y r := by
  cases r; cases g <;> simp [Distributed,Pair.total,distribute,←e] <;> omega

def select (w : Pair) (test : Side → Bool) : Pair :=
  ⟨if test .kept then w.former else 0,if test .sold then w.buyer else 0⟩

def Allocated (w : Pair) (test : Side → Prop) (a : Pair) :=
  (test .kept → a.former=w.former) ∧ (¬test .kept → a.former=0) ∧
  (test .sold → a.buyer=w.buyer) ∧ (¬test .sold → a.buyer=0)

theorem select_iff (w : Pair) (t : Side → Bool) (p : Side → Prop)
    (eq : ∀ i, t i=true ↔ p i) (z : Pair) :
    select w t=z ↔ Allocated w p z := by
  cases z; cases a : t .kept <;> cases b : t .sold <;>
    simp [Allocated,select,←eq,a,b,eq_comm]

def assess (go : Bool) (w : Pair) (test : Side → Bool) :=
  let a := select w test
  distribute go a.former a.buyer

def Assessed (go : Prop) (w : Pair) (test : Side → Prop) (r : Pair) :=
  ∃ a, Allocated w test a ∧ Distributed go a.former a.buyer r

theorem assess_iff (g : Bool) (go : Prop) (e : g=true ↔ go) (w : Pair)
    (t : Side → Bool) (p : Side → Prop) (eq : ∀ i, t i=true ↔ p i) (r : Pair) :
    assess g w t=r ↔ Assessed go w p r := by
  simp only [Assessed,←select_iff w t p eq,←distribute_iff g go e]
  simp [assess]

def isInterest (k : Defence.Kind) := k==Defence.Kind.interest || k==Defence.Kind.damagesInterest
def Interest (k : Defence.Kind) := k=.interest ∨ k=.damagesInterest

structure Answer where
  share : Share
  thenBase : Base
  now : Base

  targetAtFiling : Person
  waitForProof : Bool
  elapsed : Nat

  excluded : Pair

  disputed : Pair
  exempted : Pair
  objection : Pair
  deriving Repr, DecidableEq

def make (f : File) (s : Share) (v : Terms) (q : Query) (b n : Base) : Answer :=
  let w := weights s v b
  let g := follows v q.kind
  ⟨s,b,n,target f.box q.submitted f.move.old [f.move],Mail.wait f.box q.submitted f.move,
    if debtorLate .literal (delay f q) q.period then b.total else 0,
    select w (blocked f q),
    assess g w (fun _ => isInterest q.kind),
    assess g w (exempt f q),
    assess g w (opposed f s v q)⟩




def knownPast (v : Terms) (s : Share) (b : Base) :=
  b.intervening==0 || s.prior.b.units==0 || v.past.isSome

def checks (f : File) (v : Terms) (q : Query) :=
  f.move.date.through q.submitted && q.period.through q.submitted &&
  q.submitted.through q.asOf && sequenceOK f.box f.move q.asOf && proper f.move v

def evaluate (f : File) (v : Terms) (q : Query) : Option Answer := do
  if !(checks f v q) then none else
  let s ← openBook f
  let b ← point f s q.period
  let n ← point f s q.submitted
  if knownPast v s b then some (make f s v q b n) else none

def Valid (f : File) (v : Terms) (q : Query) :=
  f.move.date.through q.submitted=true ∧ q.period.through q.submitted=true ∧
  q.submitted.through q.asOf=true ∧ ConsistentDates f.box f.move q.asOf ∧
  Linked f.move .creditInterest v.fee ∧ Linked f.move .lateInterest v.penalty ∧
  ∀ x y, v.fee=some x → v.penalty=some y → x.term.key≠y.term.key

theorem checks_iff (f v q) : checks f v q=true ↔ Valid f v q := by
  simp only [checks,Valid,Bool.and_eq_true,sequence_iff,proper_iff,and_assoc]

def Results (f : File) (v : Terms) (q : Query) (a : Answer) :=
  let w := weights a.share v a.thenBase
  let g := Travels v q.kind
  ((Silent f.box q.submitted [f.move] ∧ f.move.old=a.targetAtFiling) ∨
    ∃ m, Final f.box q.submitted [f.move] m ∧ m.next=a.targetAtFiling) ∧
  (a.waitForProof=true ↔
   (∃ x ∈ f.box.letters, Effective f.box.view f.move q.submitted x) ∧
   (∀ x ∈ f.box.letters, Effective f.box.view f.move q.submitted x → x.fromParty≠f.move.old) ∧
   (∀ p ∈ f.box.evidence, ¬Proves f.move q.submitted p)) ∧
  (if f.original.terms.due.earlier q.period then a.thenBase.total else 0)=a.elapsed ∧
  Allocated w (Prevented f q) a.excluded ∧
  Assessed g w (fun _ => Interest q.kind) a.disputed ∧
  Assessed g w (Exempt f q) a.exempted ∧
  Assessed g w (fun i => Exempt f q i ∧ CanPlead f a.share v q i) a.objection

theorem make_iff (f v q a) :
    make f a.share v q a.thenBase a.now=a ↔ Results f v q a := by
  have l : debtorLate .literal (delay f q) q.period = f.original.terms.due.earlier q.period := by
    simp [debtorLate,late,delay,obstacle,Option.any]
  have i (_ : Side) : isInterest q.kind=true ↔ Interest q.kind := by simp [isInterest,Interest]
  have b (x y : Bool) : (x=true ↔ y=true) ↔ y=x := by cases x <;> cases y <;> decide
  cases a
  simp only [Results,←target_iff,←Mail.delay_iff,b,←select_iff _ _ _ (blocked_iff f q),
    ←assess_iff _ _ (follows_iff v q.kind) _ _ _ i,
    ←assess_iff _ _ (follows_iff v q.kind) _ _ _ (exempt_iff f q),
    ←assess_iff _ _ (follows_iff v q.kind) _ _ _ (opposed_iff f _ v q),
    make,Answer.mk.injEq,true_and,l]
  <;> rfl

def PermittedAnswer (f : File) (v : Terms) (q : Query) (a : Answer) :=
  Valid f v q ∧ Opened f a.share ∧ At f a.share q.period a.thenBase ∧
  At f a.share q.submitted a.now ∧
  (a.thenBase.intervening=0 ∨ a.share.prior.b.units=0 ∨ ∃ i, v.past=some i) ∧
  Results f v q a

theorem evaluate_iff (f v q a) : evaluate f v q=some a ↔ PermittedAnswer f v q a := by
  have past (s b) : knownPast v s b=true ↔
      b.intervening=0 ∨ s.prior.b.units=0 ∨ ∃ i, v.past=some i := by
    cases e : v.past <;> simp [knownPast,e,or_assoc]
  simp only [evaluate,Bool.not_eq_true',Bool.eq_false_iff,ite_not,guard_some,
    Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq,checks_iff,
    openBook_iff,point_iff,past,PermittedAnswer,←make_iff]
  constructor
  · rintro ⟨h,s,hs,b,hb,n,hn,k,rfl⟩
    exact ⟨h,hs,hb,hn,k,rfl⟩
  · rintro ⟨h,hs,hb,hn,k,r⟩
    exact ⟨h,_,hs,_,hb,_,hn,k,r⟩


def Pair.Below (x y : Pair) := x.former≤y.former ∧ x.buyer≤y.buyer

theorem monotone (g w) (t u : Side → Bool) (h : ∀ i, t i=true → u i=true) :
    (assess g w t).Below (assess g w u) := by
  have l (i : Side) (n : Nat) : (if t i then n else 0)≤(if u i then n else 0) := by
    split
    · next e => rw [if_pos (h i e)]; exact Nat.le_refl _
    · exact Nat.zero_le _
  have a := l .kept w.former
  have b := l .sold w.buyer
  cases g <;> simp [assess,select,distribute,Pair.Below] <;> omega

theorem totals (g w) (t : Side → Bool) : (assess g w t).total=(select w t).total := by
  cases g <;> simp [assess,distribute,Pair.total]

theorem evidence (f v q a) (e : evaluate f v q=some a) :
    a.objection.Below a.exempted ∧ a.exempted.Below a.disputed ∧
    a.exempted.total≤a.excluded.total ∧ a.excluded.total≤a.elapsed ∧
    a.elapsed≤a.thenBase.total := by
  have makeEq := (make_iff ..).mpr ((evaluate_iff ..).mp e).2.2.2.2.2
  generalize a.thenBase=b at makeEq
  generalize a.share=s at makeEq
  generalize a.now=n at makeEq
  subst a
  have m (i) (h : exempt f q i=true) : isInterest q.kind=true := by
    simpa [isInterest] using ((exempt_iff ..).mp h).2.2
  have j := monotone true (weights s v b) (exempt f q) (blocked f q)
    (fun _ h => ((Bool.and_eq_true ..).mp h).1)
  refine ⟨monotone _ _ _ _ (fun _ h => ((Bool.and_eq_true ..).mp h).1),
    monotone _ _ _ _ m,?_,?_,?_⟩
  · simp only [make,totals]
    simp [assess,distribute,Pair.Below] at j
    exact Nat.add_le_add j.1 j.2
  · simp only [make]
    split
    · have sum := weights_sum s v b
      simp only [Pair.total] at sum
      unfold select Pair.total
      simp only
      split <;> split <;> omega
    · next no =>
        have z (i) : blocked f q i=false := Bool.eq_false_iff.mpr
          fun h => no ((twoClocks ..).mp h).2.2.2.1
        simp [select,z,Pair.total]
  · simp only [make]; split <;> omega



theorem coverage (f v q a) (e : evaluate f v q=some a) (k : Interest q.kind) :
    a.disputed.total=a.thenBase.total ∧ a.disputed.total+a.thenBase.paid=f.original.b.units ∧
    a.now.kept+a.now.sold+a.now.paid=f.original.b.units ∧
    a.objection.total≤a.thenBase.total := by
  obtain ⟨valid,h,p,n,_,res⟩ := (evaluate_iff ..).mp e
  have old := conserve _ _ _ _ p
  have now := conserve _ _ _ _ n
  have gone := afterMove _ _ _ _ ((openBook_iff ..).mpr h) n valid.1
  simp only [Base.total,gone,Nat.add_zero] at now
  have d : a.disputed.total=a.thenBase.total := by
    obtain ⟨x,⟨j,_,l,_⟩,u,_⟩ := res.2.2.2.2.1
    rw [u,j k,l k]
    exact weights_sum ..
  obtain ⟨⟨x,y⟩,_,_⟩ := evidence _ _ _ _ e
  exact ⟨d,d.symm ▸ old,now,by unfold Pair.total at *; omega⟩



def belongs (x : Pair) (i : Nat) : Side → Prop
  | .kept => i<x.former
  | .sold => x.former≤i ∧ i<x.total

theorem uniqueUnit (f v q a) (e : evaluate f v q=some a) (k : Interest q.kind) (i : Nat) :
    (i<a.thenBase.total ↔ belongs a.disputed i .kept ∨ belongs a.disputed i .sold) ∧
    ¬(belongs a.disputed i .kept ∧ belongs a.disputed i .sold) := by
  have d := (coverage _ _ _ _ e k).1
  simp only [belongs,Pair.total] at d ⊢
  omega

theorem recipient (f v q a) (e : evaluate f v q=some a) (k : Interest q.kind) :
    let w := weights a.share v a.thenBase
    (Travels v q.kind → a.disputed=w) ∧
    (¬Travels v q.kind → a.disputed=⟨a.thenBase.total,0⟩) ∧
    (¬Travels v q.kind → a.objection.buyer=0) := by
  have res := ((evaluate_iff ..).mp e).2.2.2.2.2
  obtain ⟨x,⟨_,_,l,_⟩,t,r,y⟩ := res.2.2.2.2.1
  have cap := (evidence _ _ _ _ e).1.2
  have bound := (evidence _ _ _ _ e).2.1.2
  have eq := (coverage _ _ _ _ e k).1
  have eqPair (z w : Pair) (h : z.total=w.total) (i : z.buyer=w.buyer) : z=w := by
    cases z; cases w; simp only [Pair.total,Pair.mk.injEq] at *; omega
  have former (h : ¬Travels v q.kind) : a.disputed.buyer=0 := by
    have := y h
    unfold Pair.total at t; omega
  refine ⟨fun h => eqPair _ _ (eq.trans (weights_sum ..).symm) ((r h).trans (l k)),
    fun h => eqPair _ _ ?_ (former h),?_⟩
  · simpa [Pair.total] using eq
  · intro h; have := former h; omega



theorem allProtected (f v q a) (e : evaluate f v q=some a)
    (h : ∀ i, Exempt f q i ∧ CanPlead f a.share v q i) :
    a.objection=a.disputed ∧ a.exempted=a.disputed ∧ a.excluded.total=a.thenBase.total := by
  have k : Interest q.kind := (h .kept).1.2.2
  have g : isInterest q.kind=true := by simpa [isInterest,Interest] using k
  have o (i) := (opposed_iff ..).mpr (h i)
  have x (i) := (exempt_iff ..).mpr (h i).1
  have b (i) := (blocked_iff ..).mpr (h i).1.1
  have w := (make_iff ..).mpr ((evaluate_iff ..).mp e).2.2.2.2.2
  have sum := weights_sum a.share v a.thenBase
  generalize a.share=s at w o sum
  generalize a.thenBase=p at w sum
  generalize a.now=n at w
  subst a
  simp [make,assess,select,o,x,b,g,Pair.total] at sum ⊢
  exact sum






theorem full (f q a) (e : evaluate f {} q=some a)
    (one : Single f) (all : a.share.prior.b.units=0)
    (old : q.barrier.against=f.move.old) (g : q.ground=q.period) (proof : q.proved=true) :
    a.objection.former=0 ∧
    atPeriod q.mode f.original f.box (record f) q.kind q.barrier
      q.period q.available q.learned q.submitted q.asOf=some a.objection.buyer := by
  obtain ⟨valid,opened,atP,atU,_,res⟩ := (evaluate_iff ..).mp e
  have h := (openBook_iff ..).mpr opened
  obtain ⟨u,up,units,obs,_⟩ := replayFull _ _ _ _ h one all atP
  obtain ⟨z,zu,_,_,finish⟩ := replayFull _ _ _ _ h one all atU
  obtain ⟨first,hist,last⟩ := finish valid.1
  have follow : follows {} q.kind=true := by cases q.kind <;> rfl
  have existsOld := (paymentsBound _ _ _ _ atP).1
  have zero : a.thenBase.kept=0 := by omega
  have w : weights a.share {} a.thenBase=⟨0,a.thenBase.total⟩ := by
    simp [weights,all,Base.total,zero]
  have same : response q.mode z f.box q.kind (obstacle u.current q.barrier)
      q.period q.available q.learned q.submitted q.asOf = opposed f a.share {} q .sold := by
    rw [Bool.eq_iff_iff,asResponse f a.share {} q h old g proof follow,obs]
    simp only [response,raised,put,reply,returned,carried,present,initial,
      first,hist,last,delay]
    rfl
  have ans : assess (follows {} q.kind) (weights a.share {} a.thenBase)
      (opposed f a.share {} q)=a.objection :=
    (assess_iff _ _ (follows_iff ..) _ _ _ (opposed_iff f a.share {} q) _).mpr res.2.2.2.2.2.2
  rw [←ans,w,follow]
  simp [atPeriod,valid.2.1,valid.2.2.1,up,zu,same,units,assess,select,distribute]




def Grounds (f : File) (q : Query) :=
  Interest q.kind ∧ q.ground.through q.period=true ∧
  Causal (delay f q) q.ground ∧ Causal (delay f q) q.period ∧
  q.proved=true ∧ q.ground.through q.available=true ∧ q.ground.through q.learned=true ∧
  q.available.through q.submitted=true ∧ q.learned.through q.submitted=true

def OriginalCase (f : File) (v : Terms) (q : Query) : Side → Prop
  | .kept => Grounds f q
  | .sold => Grounds f q ∧ Timely f q.ground q.submitted ∧
    (Travels v q.kind → q.mode=.basis ∨ Timely f q.available q.submitted)

def BuyerCase (f : File) (q : Query) : Side → Prop
  | .kept => False
  | .sold => Grounds f q ∧ ∃ l ∈ f.box.letters, Effective f.box.view f.move q.ground l



theorem roles (f v q a) (e : evaluate f v q=some a) (i : Side) :
    opposed f a.share v q i=true ↔
      (q.barrier.against=f.move.old ∧ OriginalCase f v q i) ∨
      (q.barrier.against=f.move.next ∧ BuyerCase f q i) := by
  obtain ⟨valid,book,_⟩ := (evaluate_iff ..).mp e
  have h := (openBook_iff ..).mpr book
  obtain ⟨old,buyer,different,_⟩ := opening _ _ h
  obtain ⟨_,key,debtor,_,key',debtor'⟩ := sameTerms _ _ h
  have money : (delay f q).money=true := by
    obtain ⟨_,only,z,r,ok,_⟩ := book
    have shape := sameRightAfter _ _ _ _ ((Mail.checked ..).mp r).2
      (fun y j => only y (List.mem_filter.mp j).1)
    have m := ((Bool.and_eq_true ..).mp ((cleared_iff ..).mpr ok)).1
    rw [shape] at m
    exact m
  rw [opposed_iff]
  by_cases first : q.barrier.against=f.move.old
  · cases i <;> cases t : follows v q.kind <;>
      simp [Exempt,Prevented,OnSide,CanPlead,Existing,initial,beginAt,plea,OriginalCase,
        Grounds,Interest,first,different,valid.1,valid.2.2.1,old,buyer,key,key',debtor,debtor',
        money,←follows_iff,t,and_assoc,and_left_comm,and_comm]
  · cases i <;>
      simp [Exempt,Prevented,OnSide,CanPlead,Existing,initial,beginAt,plea,BuyerCase,
        Grounds,Interest,first,valid.1,valid.2.2.1,old,buyer,key,key',debtor,debtor',
        money,and_assoc,and_left_comm,and_comm]

theorem bases_iff (f v q a) (e : evaluate f v q=some a) (z : Pair) :
    a.objection=z ↔ Assessed (Travels v q.kind) (weights a.share v a.thenBase)
      (fun i => (q.barrier.against=f.move.old ∧ OriginalCase f v q i) ∨
                (q.barrier.against=f.move.next ∧ BuyerCase f q i)) z := by
  have res := ((evaluate_iff ..).mp e).2.2.2.2.2
  have ans : assess (follows v q.kind) (weights a.share v a.thenBase)
      (opposed f a.share v q)=a.objection :=
    (assess_iff _ _ (follows_iff ..) _ _ _ (opposed_iff f a.share v q) _).mpr res.2.2.2.2.2.2
  rw [←ans]
  exact assess_iff _ _ (follows_iff ..) _ _ _ (roles _ _ _ _ e) _

end Dogma.Cession.InterestShare
