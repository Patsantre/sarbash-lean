import Dogma.PromiseBill
import Dogma.BackingAsset



set_option autoImplicit false
namespace Dogma.Personal.Volume.Lot
open Promise Backing Backing.Asset

structure Opinion where
  asset : Key
  worth : Nat
  deal : Deal
  debt : Key
  overdue : Nat
  slight : Evidence
  excessive : Evidence
  record : File
  unit : Key
  asOf : Moment
  deriving DecidableEq, Repr

structure Collection where
  asset : Key
  deal : Deal
  debt : Key
  recipient : Person
  currency : Key
  date : Moment
  sum : Nat
  deriving DecidableEq, Repr

def ref (x : DebtBalance) (i : Paper) (f : Fund) : Request :=
  let b := x.principal
  ⟨⟨b,.pledge,f.provider,b.creditor,b.key,b.deal⟩,
    ⟨b.key,b.debtor,b.creditor,.contract,x.due,x.due,Nat.le_refl _⟩,i⟩

def fit (x : DebtBalance) (i : Paper) (f : Fund) (j : Opinion) :=
  let b := x.principal
  i.method==.pledge && b.basis==.agreement && f.eligible &&
  f.provider==b.debtor && f.beneficiary==b.creditor && f.deal==b.deal && f.principal==b.key &&
  j.asset==f.item && j.worth==f.value && j.deal==b.deal && j.debt==b.key &&
  j.overdue==x.due && i.recognizes b.key .contract

def actual (x : DebtBalance) (f : Fund) (a t : Moment) : Option Collection → Option Nat
  | none => some 0
  | some y =>
    if y.asset==f.item && y.deal==x.principal.deal && y.debt==x.principal.key &&
      y.recipient==x.principal.creditor && y.currency==x.currency &&
      a.earlier y.date && y.date.through t && decide (0<y.sum) then some y.sum else none

structure Answer where
  small : Bool
  outOfScale : Bool
  fromAsset : Nat
  received : Nat
  fromPerson : Nat
  deriving DecidableEq, Repr

def combine (j : Opinion) (limit debt secured paid : Nat) :=
  let choices := Bill.variants.filter fun v =>
    j.slight.allows v.1 && j.excessive.allows v.2
  (choices.map fun v => Answer.mk v.1 v.2 (if v.1 && v.2 then 0 else min debt secured)
    paid (min limit (debt-paid))).filter fun u => decide (u.received ≤ u.fromAsset)

def exactFile (x : DebtBalance) (a : Moment) (j : Opinion) :=
  j.record==x.file && j.record.debt==x.principal && j.unit==x.currency &&
  j.record.debt.object==.money j.unit && j.asOf==a

def examine (c : Cover) (x : DebtBalance) (a t : Moment) (i : Paper)
    (f : Fund) (j : Opinion) (y : Option Collection) : Option (List Answer) := do
  let r ← recover c x a
  let n ← capacity (ref x i f)
  let paid ← actual x f a t y
  if fit x i f j && exactFile x a j && x.component==.principal && c.guaranty.route==.solidary &&
      r.instrument != x.principal.key && a.through t && c.guaranty.activeOn t.day then
    some (combine j r.qty x.due (min f.value n) paid)
  else none

theorem possibilities (j l d z n s b u v w) :
    Answer.mk s b u v w ∈ combine j l d z n ↔
      j.slight.allows s=true ∧ j.excessive.allows b=true ∧
      u=(if s && b then 0 else min d z) ∧ v=n ∧ v≤u ∧ w=min l (d-v) := by
  have each (a c : Bool) : (a,c) ∈ Bill.variants := by cases a <;> cases c <;> decide
  simp only [combine,List.mem_filter,List.mem_map,Answer.mk.injEq,decide_eq_true_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨p,q⟩,⟨_,h,k⟩,rfl,rfl,rfl,rfl,rfl⟩,e⟩
    exact ⟨h,k,rfl,rfl,e,rfl⟩
  rintro ⟨h,k,rfl,rfl,e,rfl⟩
  exact ⟨⟨(s,b),⟨each ..,h,k⟩,rfl,rfl,rfl,rfl,rfl⟩,e⟩

theorem paired (x i f j) (h : fit x i f j=true) :
    f.provider=x.principal.debtor ∧ f.beneficiary=x.principal.creditor ∧
    j.asset=f.item ∧ j.worth=f.value ∧ j.deal=f.deal ∧ j.debt=f.principal ∧
    j.overdue=x.due ∧ i.securedId=x.principal.key := by
  simp only [fit,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨_,_,_,a,b,d,e,r,v,y,z,k,recg⟩ := h
  have g := ((current_iff i (ref x i f).debt).mp recg).2.1
  exact ⟨a,b,r,v,y.trans d.symm,z.trans e.symm,k,g⟩

theorem sameFile (c x a t i f j y z)
    (h : examine c x a t i f j y=some z) :
    j.record=x.file ∧ j.record.debt=x.principal ∧ j.unit=x.currency ∧
    j.record.debt.object=.money j.unit ∧ j.asOf=a := by
  simp only [examine,bind,Option.bind_eq_some] at h
  obtain ⟨_,_,_,_,_,_,u⟩ := h
  split at u <;> try contradiction
  rename_i g
  simp only [Bool.and_eq_true,and_assoc] at g
  simpa only [exactFile,Bool.and_eq_true,beq_iff_eq,and_assoc] using g.2.1

theorem joint (c x a t i f j y r)
    (h : ∃ ys, examine c x a t i f j y=some ys ∧ r ∈ ys) :
    ∃ p, recover c x a=some p ∧ fit x i f j=true ∧ actual x f a t y=some r.received ∧
      r.received+r.fromPerson≤x.due ∧ r.fromPerson=min p.qty (x.due-r.received) ∧
      (r.small=true → r.outOfScale=true →
        r.fromAsset=0 ∧ r.received=0 ∧ r.fromPerson=p.qty) := by
  obtain ⟨ys,e,m⟩ := h
  simp only [examine,bind,Option.bind_eq_some] at e
  obtain ⟨p,k,cost,_,paid,amt,gate⟩ := e
  split at gate <;> try contradiction
  rename_i g
  simp only [Bool.and_eq_true,and_assoc] at g
  injection gate with eq
  subst ys
  cases r
  obtain ⟨_,_,u,rfl,q,rfl⟩ := (possibilities ..).mp m
  have bound : p.qty ≤ x.due := by
    obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp k
    exact Nat.min_le_left ..
  refine ⟨p,k,g.1,amt,?_,rfl,?_⟩
  · simp only
    split at u <;> omega
  simp only
  rintro rfl rfl
  simp at u
  omega
end Dogma.Personal.Volume.Lot
