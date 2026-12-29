import Dogma.WindupSpecial
set_option autoImplicit false
namespace Dogma.Windup.Fund




structure Plan where
  opening : Book
  law : Mandate
  keyReserve : Key
  currency : Key
  ageNow : Nat
  limitAge : Nat
  installment : Nat
  deriving Repr, DecidableEq

def years (p : Plan) := p.limitAge-p.ageNow
def target (p : Plan) := years p*p.installment
def capital (p : Plan) : Bond :=
  let b := p.opening.obligation
  ⟨p.keyReserve,b.deal,b.key,.derived b.key,b.debtor,p.law.successor,
    .doAct,.money p.currency,target p⟩
def service (p : Plan) := Cession.replace p.opening.obligation .debtor p.law.successor
def elapsed (p : Plan) (c : Moment) := min (years p) (c.day-p.opening.entry.when.day)
def accrued (p : Plan) (c : Moment) := elapsed p c*p.installment

def ready (p : Plan) (c s : Moment) :=
  let q := p.opening
  q.obligation.conduct== .doAct && q.obligation.object== .money p.currency &&
  q.settled.isEmpty && p.keyReserve != q.obligation.key && decide (0<years p ∧ 0<p.installment) &&
  q.obligation.units==target p &&
  decideCase q c s (.reassigned p.law)==some ⟨.reassigned,some (service p),0⟩

theorem source (p c s) (h : ready p c s=true) :
    Legal p.opening p.law ∧ Closed p.opening.entry c s ∧
    (service p).debtor=p.law.successor ∧ (service p).creditor=p.law.beneficiary ∧
    (service p).units=target p ∧ (capital p).key≠(service p).key := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨_,k⟩,_⟩,u⟩,h⟩ := h
  obtain ⟨_,a,v,_⟩ := (statutory ..).mp h
  exact ⟨v,a,rfl,v.2.2.2.2.2.2.2.1.symm,u,k⟩

def acceptable (p : Plan) (c : Moment) (xs : List (Item Delivery)) :=
  Trace.ordered xs && xs.all fun x =>
   x.time.through c &&
   (((capital p).direct x && p.law.validFrom.through x.time && x.time.earlier p.opening.entry.when) ||
     ((service p).direct x && p.opening.entry.when.earlier x.time &&
       decide (volume (service p) x.time xs≤accrued p x.time)))

structure Ledger where
  reserved : Nat
  shortfall : Nat
  used : Nat
  outstanding : Nat
  future : Nat
  deriving Repr, DecidableEq
def summary (p : Plan) (c : Moment) (r u : Nat) : Ledger :=
  ⟨r,target p-r,u,accrued p c-u,target p-accrued p c⟩

def run (p : Plan) (c s : Moment) (xs : List (Item Delivery)) :=
  let r := volume (capital p) c xs
  let u := volume (service p) c xs
  if ready p c s && acceptable p c xs && decide (r≤target p ∧ u≤accrued p c)
    then some (summary p c r u) else none

def Admissible (p : Plan) (c : Moment) (xs : List (Item Delivery)) :=
  Trace.Admissible xs ∧ ∀ x ∈ xs, x.time.through c=true ∧
  ((Qualifies (capital p) x ∧ p.law.validFrom.through x.time=true ∧ x.time.earlier p.opening.entry.when=true) ∨
    (Qualifies (service p) x ∧ p.opening.entry.when.earlier x.time=true ∧
      volume (service p) x.time xs≤accrued p x.time))

theorem admissible (p c xs) : acceptable p c xs=true ↔ Admissible p c xs := by
  simp [acceptable,Admissible,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

theorem computed (p c s xs z) :
    run p c s xs=some z ↔ ready p c s=true ∧ Admissible p c xs ∧
    ∃ r u, Received (capital p) c xs r ∧ Received (service p) c xs u ∧
    r≤target p ∧ u≤accrued p c ∧ summary p c r u=z := by
  simp [run,admissible,←received_iff,and_assoc]

theorem distinct (p c s xs z x) (h : run p c s xs=some z) (k : Qualifies (capital p) x) :
    ¬Qualifies (service p) x := by
  have r := (source _ _ _ ((computed ..).mp h).1).2.2.2.2.2
  exact fun v => r (k.2.1.symm.trans v.2.1)

theorem balances (p c s xs z) (h : run p c s xs=some z) :
    z.reserved+z.shortfall=target p ∧ z.used+z.outstanding=accrued p c ∧
    z.used+z.outstanding+z.future=target p := by
  obtain ⟨_,_,r,u,_,_,n,k,rfl⟩ := (computed ..).mp h
  have g : accrued p c≤target p := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  simp only [summary]
  omega
end Dogma.Windup.Fund
