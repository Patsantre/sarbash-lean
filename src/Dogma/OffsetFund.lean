import Dogma.OffsetBanCourse
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit.Fund




structure Charge where
  key : Key
  deal : Deal
  payer : Person
  holder : Person
  currency : Nat
  deriving Repr, DecidableEq
structure Issue where
  due : Charge
  covered : Evidence
  statute : Evidence
  deriving Repr, DecidableEq

def filed (r : Registry) (c : Charge) :=
  (r.rights c.key).any fun f =>
    f.b.key==c.key && f.b.deal==c.deal && f.b.debtor==c.payer && f.b.creditor==c.holder &&
    c.payer != c.holder && f.b.object==.money c.currency && f.b.conduct==.doAct &&
    decide (0<f.b.units)
def Identified (r : Registry) (c : Charge) :=
  ∃ f, r.rights c.key=some f ∧ f.b.key=c.key ∧ f.b.deal=c.deal ∧
    f.b.debtor=c.payer ∧ f.b.creditor=c.holder ∧ c.payer≠c.holder ∧
    f.b.object=.money c.currency ∧ f.b.conduct=.doAct ∧ 0<f.b.units

theorem filed_iff (r c) : filed r c=true ↔ Identified r c := by
  cases e : r.rights c.key <;> simp [filed,Identified,e,Option.any,and_assoc]

def restrict (k : Key) (x : Bool × Bool) (f : Hearing.File) :=
  if x.1 && x.2 && (k==f.d.active.b.key || k==f.d.passive.b.key)
  then {f with prohibited:=true} else f
def adapted (r : Registry) (k : Key) (x : Bool × Bool) :=
  {r with acts:=fun i => (r.acts i).map (restrict k x)}

def tracks (r : Registry) (q : Issue) (m : Copies) (p : Policy) (xs : List Event) (ts : List Moment) :=
  if filed r q.due then
    some (q.covered.options.bind fun a => q.statute.options.map fun b =>
      ((a,b),ts.map (Detail.audit m (adapted r q.due.key (a,b)) p xs)))
  else none

theorem versions (r q m p xs ts a b ys) :
    (∃ out,tracks r q m p xs ts=some out ∧ ((a,b),ys)∈out) ↔
    Identified r q.due ∧ q.covered.allows a=true ∧ q.statute.allows b=true ∧
      ts.map (Detail.audit m (adapted r q.due.key (a,b)) p xs)=ys := by
  cases g : filed r q.due with
  | false => simp [tracks,←filed_iff,g]
  | true =>
    simp [tracks,←filed_iff,g,Joint.collect,List.mem_map,Evidence.option_iff]
    constructor
    · rintro ⟨_,u,_,v,⟨rfl,rfl⟩,eq⟩;exact ⟨u,v,eq⟩
    · rintro ⟨u,v,eq⟩;exact ⟨_,u,_,v,⟨rfl,rfl⟩,eq⟩

theorem unchanged (r k x s e msg) :
    cash (adapted r k x) s e msg=cash r s e msg := rfl

theorem other (r k x i f) (act : r.acts i=some f)
    (a : k≠f.d.active.b.key) (b : k≠f.d.passive.b.key) :
    (adapted r k x).acts i=some f := by simp [adapted,act,restrict,a,b]

theorem neither (r k m p xs t z ds)
    (ok : Detail.audit m (adapted r k (true,true)) p xs t=some (z,ds))
    (l i a b n) (inside : l ∈ z.lines) (net : l.action=.net i a b n) :
    k≠a ∧ k≠b := by
  have v := ((Detail.history ..).mp ok).2.1
  rw [← (advance_iff ..).mpr v] at inside
  obtain ⟨e,_,s,posted,_⟩ := Ban.recordedLine _ _ _ _ _ _ inside
  obtain ⟨_,_,_,f,_,_,src,_,_,debit,allowed⟩ := Ban.origin _ _ _ _ _ _ _ _ _ _ posted net
  rw [debit.2.2.1,debit.2.2.2.1]
  cases h : r.acts i with
  | none => simp [adapted,h] at src
  | some g =>
    simp only [adapted,h,Option.map,Option.some.injEq] at src
    subst f
    by_cases same : k=g.d.active.b.key ∨ k=g.d.passive.b.key
    · simp [restrict,same] at allowed
    · simp [restrict,same]
      exact ⟨fun e => same (.inl e),fun e => same (.inr e)⟩

end Dogma.Offset.Register.Audit.Fund
