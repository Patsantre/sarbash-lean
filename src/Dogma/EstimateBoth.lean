import Dogma.EstimateBothFacts



set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth
open Match (exposure)
open Match.Two (Amounts total)
open End.Accord (paid)



structure Principal where
  activity : Key
  lateHere : Bool
  lateElsewhere : Bool
  mainGap : Nat
  feeGap : Nat
  recourseAlone : Nat
  recourseAfter : Nat
  combinedGap : Nat
  deriving Repr, DecidableEq

def principal (p : Plan) (h : History) (z : Amounts) (t : Moment) (s : Sheets) : Principal :=
  let free := s.principal.free
  ⟨s.activity,h.bills.any (late p t true),h.bills.any (late p t false),
    (settle p.base.debt.units free).openAmount,(settle p.base.pact.price free).openAmount,
    (settle z.claim free).openAmount,exposure free (total p.base) z.claim,
    (total p.base+z.claim+p.base.pact.price)-free⟩

def PrincipalFacts (p : Plan) (h : History) (z : Amounts) (t : Moment) (s : Sheets) (r : Principal) :=
  let free := s.principal.free
  r.activity=s.activity ∧ (r.lateHere=true ↔ Delay p h t true) ∧
    (r.lateElsewhere=true ↔ Delay p h t false) ∧
    r.mainGap=p.base.debt.units-free ∧ r.feeGap=p.base.pact.price-free ∧
    r.recourseAlone=z.claim-free ∧ r.recourseAfter=z.claim-(free-total p.base) ∧
    r.combinedGap=total p.base+z.claim+p.base.pact.price-free

theorem principal_iff (p h z t s r) :
    principal p h z t s=r ↔ PrincipalFacts p h z t s r := by
  cases r
  simp only [principal,PrincipalFacts,settle,exposure,Principal.mk.injEq,← delay_iff]
  have same (x y : Bool) : (x=true ↔ y=true) ↔ y=x := by cases x <;> cases y <;> decide
  simp only [same]
  constructor <;> rintro ⟨a,b,c,d,e,f,g,k⟩ <;>
    exact ⟨a.symm,b,c,d.symm,e.symm,f.symm,g.symm,k.symm⟩



def overlap (p : Plan) (z : Amounts) := (settle p.base.debt.units z.together).extra

structure Risk where
  signal : Bool
  refundGap : Nat
  bankAfterRefund : Nat
  deriving Repr, DecidableEq




def risk (p : Plan) (h : History) (z : Amounts) (t : Moment) (free : Nat) (b : Statement) : Risk :=
  let x := overlap p z
  ⟨warning p h t b.owner,(settle x b.free).openAmount,
    exposure (free+min x b.free) (total p.base) z.claim⟩

def RiskFacts (p : Plan) (h : History) (z : Amounts) (t : Moment)
    (free : Nat) (b : Statement) (r : Risk) :=
  let x := z.together-p.base.debt.units
  (r.signal=true ↔ Signal p h t b.owner) ∧
    r.refundGap=x-b.free ∧ r.bankAfterRefund=z.claim-((free+(x-r.refundGap))-total p.base)

theorem risk_iff (p h z t free b r) :
    risk p h z t free b=r ↔ RiskFacts p h z t free b r := by
  cases r with
  | mk sig gap bank =>
    simp only [risk,RiskFacts,overlap,settle,exposure,Risk.mk.injEq,← signal_iff]
    have cap (x n : Nat) : x-(x-n)=min x n := by omega
    cases sig <;> simp <;> intro _ <;> constructor
    all_goals
      rintro ⟨e,u⟩
      subst gap
      simp only [cap] at *
      exact ⟨True.intro,u.symm⟩

structure View where
  debtor : Principal
  current : Risk
  proposed : Option Risk
  deriving Repr, DecidableEq

def view (p : Plan) (h : History) (z : Amounts) (t : Moment) (s : Sheets) : View :=
  let read := risk p h z t s.principal.free
  ⟨principal p h z t s,read s.incumbent,
    if p.identified.through t then s.candidate.map read else none⟩

def ViewFacts (p : Plan) (h : History) (z : Amounts) (t : Moment) (s : Sheets) (v : View) :=
  PrincipalFacts p h z t s v.debtor ∧ RiskFacts p h z t s.principal.free s.incumbent v.current ∧
    ((p.identified.through t=false ∧ v.proposed=none) ∨
     (p.identified.through t=true ∧ ∃ b r, s.candidate=some b ∧ v.proposed=some r ∧
       RiskFacts p h z t s.principal.free b r))

theorem view_iff (p h z t s v) (hs : Supplied p t s) :
    view p h z t s=v ↔ ViewFacts p h z t s v := by
  cases v
  cases i : p.identified.through t with
  | false => simp [view,ViewFacts,i,← principal_iff,← risk_iff,eq_comm]
  | true =>
    obtain ⟨b,m,_⟩ := hs.2.2 i
    simp [view,ViewFacts,i,m,← principal_iff,← risk_iff,eq_comm]

structure Input where
  plan : Plan
  history : History
  early : Sheets
  later : Sheets

structure Report where
  illustration : Amounts
  openDebt : Nat
  excess : Nat
  before : View
  change : View
  deriving Repr, DecidableEq

def render (i : Input) (z : Amounts) : Report :=
  let p := i.plan
  ⟨z,(balance p.base.debt p.base.x.cut p.base.given).openAmount,overlap p z,
    view p i.history z p.first i.early,view p i.history z p.change i.later⟩



def evaluate (i : Input) : Option Report := do
  let p := i.plan
  let z ← cash p
  if supplied p p.first i.early && supplied p p.change i.later then
    some (render i z)
  else none

def Result (i : Input) (r : Report) :=
  let p := i.plan
  Cash p r.illustration ∧ Supplied p p.first i.early ∧ Supplied p p.change i.later ∧
    r.openDebt=p.base.debt.units-total p.base ∧
    r.excess=r.illustration.together-p.base.debt.units ∧
    ViewFacts p i.history r.illustration p.first i.early r.before ∧
    ViewFacts p i.history r.illustration p.change i.later r.change

theorem evaluate_iff (i r) : evaluate i=some r ↔ Result i r := by
  have split : evaluate i=some r ↔ cash i.plan=some r.illustration ∧
      Supplied i.plan i.plan.first i.early ∧ Supplied i.plan i.plan.change i.later ∧
      render i r.illustration=r := by
    cases k : cash i.plan with
    | none => simp [evaluate,k]
    | some z =>
      simp only [evaluate,k,Option.bind_some]
      split
      · rename_i yes
        obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp yes
        constructor
        · intro e
          cases Option.some.inj e
          exact ⟨rfl,(supplied_iff ..).mp a,(supplied_iff ..).mp b,rfl⟩
        · rintro ⟨eq,_,_,q⟩
          rw [Option.some.inj eq]
          exact congrArg some q
      · rename_i no
        simp [Bool.and_eq_true,supplied_iff] at no
        simp
        exact fun _ a b => False.elim (no a b)
  rw [split,cash_iff]
  unfold Result
  refine and_congr_right fun _ => and_congr_right fun a => and_congr_right fun b => ?_
  cases r
  simp only [render,Report.mk.injEq,overlap,balance,settle,total,view_iff _ _ _ _ _ _ a,
    view_iff _ _ _ _ _ _ b,true_and]
  simp [eq_comm]




theorem excess_iff (i r) (ok : evaluate i=some r) :
    (0<r.excess ↔ r.openDebt<paid i.plan.base.x) ∧
    (r.openDebt=0 → r.excess=paid i.plan.base.x) := by
  obtain ⟨⟨_,ck,_,_,_,sum,_⟩,_,_,rest,x,_⟩ := (evaluate_iff ..).mp ok
  have bound := ((Match.Two.histories ..).mp ck).2.2.2.1
  have arith (a b c : Nat) (ab : a≤b) :
      (0<a+c-b ↔ b-a<c) ∧ (b-a=0 → a+c-b=c) := by omega
  rw [x,sum,rest]
  exact arith _ _ _ bound

theorem principalGaps (p h z t s r) (a : PrincipalFacts p h z t s r) :
    (0<r.mainGap ↔ s.principal.free<p.base.debt.units) ∧
    (0<r.feeGap ↔ s.principal.free<p.base.pact.price) ∧
    (r.recourseAlone=0 ∧ 0<r.recourseAfter ↔
      0<z.claim ∧ z.claim≤s.principal.free ∧ s.principal.free<total p.base+z.claim) ∧
    (0<r.combinedGap ↔ s.principal.free<total p.base+z.claim+p.base.pact.price) := by
  obtain ⟨_,_,_,m,f,u,v,w⟩ := a
  have pos (a b : Nat) : 0<a-b ↔ b<a := by omega
  have both (a n c : Nat) : c-n=0 ∧ 0<c-(n-a) ↔
      0<c ∧ c≤n ∧ n<a+c := by omega
  rw [m,f,u,v,w]
  exact ⟨pos ..,pos ..,both ..,pos ..⟩



theorem bankGap_iff (p h z t free b r) (a : RiskFacts p h z t free b r)
    (enough : total p.base ≤ free) :
    (0<r.bankAfterRefund ↔ free+min (overlap p z) b.free<total p.base+z.claim) ∧
    r.bankAfterRefund≤exposure free (total p.base) z.claim := by
  obtain ⟨_,m,k⟩ := a
  have arith (n a c x : Nat) (ok : a≤n) :
      (0<c-(n+x-a) ↔ n+x<a+c) ∧ c-(n+x-a)≤c-(n-a) := by omega
  have cap (x n : Nat) : x-(x-n)=min x n := by omega
  rw [k,m,cap]
  exact arith _ _ _ _ enough



theorem sameRisk_iff (p h z t u free a b x y)
    (l : RiskFacts p h z t free a x) (r : RiskFacts p h z u free b y) :
    x=y ↔ (Signal p h t a.owner ↔ Signal p h u b.owner) ∧
      (a.free=b.free ∨ overlap p z≤min a.free b.free) := by
  rw [← l.1,← r.1]
  obtain ⟨_,ax,ay⟩ := l
  obtain ⟨_,bx,by'⟩ := r
  cases x with
  | mk v x g =>
    cases y with
    | mk w y k =>
      simp only [Risk.mk.injEq,overlap,settle] at *
      have q : v=w ↔ (v=true ↔ w=true) := by cases v <;> cases w <;> decide
      rw [q]
      have same (a b n : Nat) : n-a=n-b ↔ a=b ∨ n≤min a b := by omega
      apply and_congr_right
      intro _
      rw [← same,← ax,← bx]
      constructor
      · exact And.left
      · intro eq
        exact ⟨eq,ay.trans (by rw [eq,by'])⟩

theorem identified_iff (i r) (ok : evaluate i=some r) :
    (r.before.proposed=none ↔ i.plan.identified.through i.plan.first=false) ∧
    r.change.proposed≠none := by
  obtain ⟨c,_,_,_,_,b,d⟩ := (evaluate_iff ..).mp ok
  have atChange := c.1.2.2.1
  constructor
  · rcases b.2.2 with ⟨l,w⟩|⟨l,_,_,_,w,_⟩ <;> simp [w,l]
  · rcases d.2.2 with ⟨l,_⟩|⟨_,_,_,_,w,_⟩
    · simp [atChange] at l
    · simp [w]

theorem comparison (i r) (ok : evaluate i=some r) :
    let p := i.plan
    ∃ b y, i.later.candidate=some b ∧ r.change.proposed=some y ∧
      (r.change.current=y ↔
        (Signal p i.history p.change p.parties.named ↔ Signal p i.history p.change p.next) ∧
        (i.later.incumbent.free=b.free ∨ r.excess≤min i.later.incumbent.free b.free)) := by
  obtain ⟨c,_,s,_,e,_,d⟩ := (evaluate_iff ..).mp ok
  obtain ⟨b,m,v⟩ := s.2.2 c.1.2.2.1
  rcases d.2.2 with ⟨l,_⟩|⟨_,w,y,j,k,h⟩
  · simp [c.1.2.2.1] at l
  · have eq := Option.some.inj (j.symm.trans m)
    subst w
    refine ⟨b,y,m,k,?_⟩
    rw [sameRisk_iff _ _ _ _ _ _ _ _ _ _ d.2.1 h,s.2.1.1,v.1,e]
    rfl

theorem overTime (i r) (ok : evaluate i=some r)
    (known : i.plan.identified.through i.plan.first=true)
    (same : i.early.principal.free=i.later.principal.free) :
    let p := i.plan
    ∃ a b x y, i.early.candidate=some a ∧ i.later.candidate=some b ∧
      r.before.proposed=some x ∧ r.change.proposed=some y ∧
      (x=y ↔ (Signal p i.history p.first p.next ↔ Signal p i.history p.change p.next) ∧
        (a.free=b.free ∨ r.excess≤min a.free b.free)) := by
  obtain ⟨c,s,t,_,e,d,f⟩ := (evaluate_iff ..).mp ok
  obtain ⟨a,m,v⟩ := s.2.2 known
  obtain ⟨b,n,w⟩ := t.2.2 c.1.2.2.1
  rcases d.2.2 with ⟨l,_⟩|⟨_,u,x,j,k,h⟩
  · simp [known] at l
  rcases f.2.2 with ⟨l,_⟩|⟨_,g,y,j',k',h'⟩
  · simp [c.1.2.2.1] at l
  have ua := Option.some.inj (j.symm.trans m)
  have gb := Option.some.inj (j'.symm.trans n)
  subst u g
  rw [same] at h
  refine ⟨a,b,x,y,m,n,k,k',?_⟩
  rw [sameRisk_iff _ _ _ _ _ _ _ _ _ _ h h',v.1,w.1,e]
  rfl



theorem excessWitness (i r) (ok : evaluate i=some r) (positive : 0<r.excess) :
    let p := i.plan
    ∃ a ∈ p.base.given, ∃ e ∈ End.Accord.money p.base.x,
      a.what.giver=p.parties.principal ∧ e.what.guarantor=p.parties.guarantor ∧
      a.what.recipient=p.parties.named ∧ e.what.beneficiary=p.parties.named ∧
      e.what.received=true ∧ a.time.earlier e.time=true ∧
      (redirect p.next a).what.recipient=p.next ∧ (post p.next e).what.beneficiary=p.next := by
  obtain ⟨c,_,_,rest,_⟩ := (evaluate_iff ..).mp ok
  have k := (cash_iff ..).mpr c
  obtain ⟨_,_,e,me,_⟩ := sameDisbursement _ _ k
  obtain ⟨_,_,_,_,original⟩ := c.2.2.2.1
  obtain ⟨_,_,_,_,_,_,supported,_⟩ := original
  have cap : paid i.plan.base.x≤i.plan.base.x.limit := supported.2.2.2.1
  have face := ((Match.Two.histories ..).mp c.2.1).2.2.1
  have high := (excess_iff _ _ ok).1.mp positive
  cases g : i.plan.base.given with
  | nil =>
    rw [rest,total,g,volume,Nat.sub_zero,face] at high
    exact False.elim (Nat.not_lt_of_ge cap high)
  | cons a xs =>
    have ma : a ∈ i.plan.base.given := by rw [g]; exact List.mem_cons_self ..
    obtain ⟨fromP,toA,alsoA,bank,got,_,newB,_,_,_,_,_,before⟩ :=
      twoRecipients _ _ k a e ma me
    exact ⟨a,ma,e,me,fromP,bank,toA,alsoA,got,before,rfl,newB⟩

end Dogma.Guarantee.EstimateBoth
