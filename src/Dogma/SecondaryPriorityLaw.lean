import Dogma.SecondaryPriority


set_option autoImplicit false
namespace Dogma.Secondary.Special.Priority

inductive Problem where
  | incomplete | duplicate | interval | unknown | concurrent
  deriving Repr, DecidableEq

def obstacle (r : Review) : Option Problem :=
  if r.complete≠.yes then some .incomplete else
  if !Many.distinct (r.norms.map Norm.id) then some .duplicate else
  if !(r.norms.all (fun n => n.start.through n.finish)) then some .interval else
  if !known r then some .unknown else
  if (select r).isNone then some .concurrent else none

theorem explained (r) : obstacle r=none ↔ ∃ k,select r=some k := by
  constructor
  · intro h
    unfold obstacle at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases q : select r <;> simp [q] at h ⊢
  · rintro ⟨k,a⟩
    have h : Complete r := by
      cases k with
      | ordinary => exact ((usual ..).mp a).1
      | special n => exact ((alone ..).mp a).1
    have w : r.norms.all (fun n => n.start.through n.finish)=true :=
      List.all_eq_true.mpr fun n j => (h.2.2 n j).1
    simp [obstacle,h.1,(Many.distinct_iff ..).mpr h.2.1,w,(determined ..).mpr h,a]



structure Order where
  provision : Key
  procedure : Key
  target : Scope
  basis : Grant
  deriving Repr, DecidableEq

inductive Proof where
  | missing
  | absent
  | documented (o : Order)
  deriving Repr, DecidableEq

structure Petition where
  docket : Review
  due : Moment
  history : Option History
  available : Nat
  rule : Key
  evidence : Proof
  deriving Repr, DecidableEq

def contains (a : Relation) (n : Norm) (o : Order) :=
  o.provision==n.id && Procedure.grant o.procedure==n.rule && o.target==matter a &&
    o.basis.key==a.debt.key && o.basis.beneficiary==a.debt.creditor &&
    o.basis.obligor==a.additional && o.basis.starts.through o.basis.last && o.basis.proof

def Identified (a : Relation) (n : Norm) (o : Order) :=
  o.provision=n.id ∧ Procedure.grant o.procedure=n.rule ∧ o.target=matter a ∧
    o.basis.key=a.debt.key ∧ o.basis.beneficiary=a.debt.creditor ∧
    o.basis.obligor=a.additional ∧ o.basis.starts.through o.basis.last=true ∧ o.basis.proof=true

theorem papers (a n o) : contains a n o=true ↔ Identified a n o := by
  simp [contains,Identified,and_assoc]

def ordinary (p : Petition) :=
  net p.docket.a p.due p.docket.date p.history .general p.available

def change (p : Petition) (n : Norm) : Option Nat :=
  if n.rule=.grant p.rule ∧ existsAt .citation p.docket.a p.docket.date=true then
    match p.evidence with
    | .missing => none
    | .absent => some 0
    | .documented o =>
      if contains p.docket.a n o then
        net p.docket.a p.due p.docket.date p.history (.replaceCall o.basis) p.available
      else none
  else none

def screen (p : Petition) := consult p.docket (ordinary p) (change p)

theorem specialOrder (p n x) : screen p=some (.special n,some x) ↔
    Complete p.docket ∧ others p.docket=[n] ∧ n.rule=.grant p.rule ∧
    Established .citation p.docket.a p.docket.date ∧
      ((p.evidence=.absent ∧ x=0) ∨
        ∃ o,p.evidence=.documented o ∧ Identified p.docket.a n o ∧
          net p.docket.a p.due p.docket.date p.history (.replaceCall o.basis) p.available=some x) := by
  rw [screen,overrideRule,←source_iff]
  unfold change
  split
  · next h =>
      cases p.evidence with
      | missing => simp
      | absent => simp [h.1,h.2,eq_comm]
      | documented o =>
        cases w : contains p.docket.a n o <;> simp [h.1,h.2,←papers,w]
  next h =>
    constructor
    · rintro ⟨_,_,k⟩;contradiction
    · rintro ⟨_,_,g,t,_⟩; exact (h ⟨g,t⟩).elim

theorem generalOrder (p x) : screen p=some (.ordinary,x) ↔
    Complete p.docket ∧ (¬∃ n,Displaces p.docket n) ∧ ordinary p=x := fallback ..



def ordinaryGate (q : Assets.Question) : Option Evidence :=
  if Assets.live q then
    some (Evidence.ofOption (some (decide (0<Assets.unpaid q ∧ 0<schedule .receipt q.h q.date))))
  else none

def ownerGate (q : Assets.Question) (norms : List Norm) (full : Evidence)
    (key : Key) (v : Assets.View) :=
  consult ⟨q.a,q.date,norms,full⟩ (ordinaryGate q)
    (fun n => if n.rule=.assets key then Assets.assess v q else none)

theorem onAssets (q xs full key n) :
    ownerGate q xs full key .refusal=some (.special n,some .yes) ↔
      Complete ⟨q.a,q.date,xs,full⟩ ∧ others ⟨q.a,q.date,xs,full⟩=[n] ∧
      n.rule=.assets key ∧ Assets.Valid q ∧ Assets.Identified q.a q.date q.estate ∧
      (∃ k,Assets.Valued q.estate.assets k) ∧ Assets.Refusal q ∧
      ∀ k,Assets.Valued q.estate.assets k → k+volume q.a.debt q.date q.payments<q.a.debt.units := by
  rw [ownerGate,overrideRule,←Assets.two]
  by_cases h : n.rule=.assets key <;> simp [h]

end Dogma.Secondary.Special.Priority
