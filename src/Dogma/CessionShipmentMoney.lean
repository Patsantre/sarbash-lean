import Dogma.CessionShipment


set_option autoImplicit false
namespace Dogma.Cession.Shipment
structure Rider where
  contract : Deal
  move : Move
  objection : Key
  supplyFor : Bond
  cutoff : Moment
  buyer : Person
  withParty : Person
  agreed : Moment
  deriving Repr, DecidableEq

def applies (f : File) (r : Rider) :=
  r.contract==f.sale.contract && r.move==f.sale.m && r.objection==f.objection &&
    r.supplyFor==supply f && r.cutoff==f.deliveryDue && r.buyer==f.sale.m.next && r.withParty==f.sale.m.old && r.agreed==f.sale.m.date

theorem applies_iff (f r) : applies f r=true ↔
    r.contract=f.sale.contract ∧ r.move=f.sale.m ∧ r.objection=f.objection ∧
    r.supplyFor=supply f ∧ r.cutoff=f.deliveryDue ∧ r.buyer=f.sale.m.next ∧ r.withParty=f.sale.m.old ∧ r.agreed=f.sale.m.date := by
  simp [applies,and_assoc]

structure Risk where
  terms : List Rider
  allowed : Bool
  complete : Bool
  finalLoss : Evidence
  deriving Repr, DecidableEq

def taken (f : File) (s : Risk) :=
  if s.terms.any (applies f) then [f.objection] else []

def policy (f : File) (s : Risk) : Return.Risk :=
  ⟨f.sale.m,.objection f.objection,taken f s,s.allowed,s.complete⟩

def basis (f : File) : Warranty.Finding :=
  let m := f.sale.m
  ⟨m.deal,m.key,m.old,f.deliveryDue.day,f.submitted.day,.objection f.objection,true,true,m⟩

def received (f : File) (l : Ledger) (t : Moment) :=
  volume (unit f).acquired.b t l.fromDebtor

def demand (f : File) (l : Ledger) (t : Moment) (s : Risk) (a : Return.Allocation)
    (w : Return.Test) (n : Nat) :=
  if n=0 ∨ s.finalLoss=.no then Return.Result.outside
  else if s.finalLoss≠.yes ∨ received f l t+n≠f.sale.right.b.units then .assess
  else Return.claim f.sale.m (policy f s) w a (Exchange.paid f.sale t l.forSale)
    f.sale.right.b.units n t.day t.day [basis f] []

def calculate (f : File) (b : Mail.Box) (l : Ledger) (v : Defence.Reading) (t : Moment)
    (s : Risk) (a : Return.Allocation) (w : Return.Test) :=
  (defence f b l v t).map fun n => (n,demand f l t s a w n)

theorem report (f b l v t s a w n r) :
    calculate f b l v t s a w=some (n,r) ↔
      defence f b l v t=some n ∧ demand f l t s a w n=r := by
  simp [calculate]
  exact ⟨fun ⟨_,k,rfl,j⟩ => ⟨k,j⟩,fun ⟨k,j⟩ => ⟨_,k,rfl,j⟩⟩

theorem preserved (f b l v t s a w z j k) :
    (calculate f b l v t s a w).map Prod.fst=(calculate f b l v t z j k).map Prod.fst := by
  cases h : defence f b l v t <;> simp [calculate,h]

theorem justified {f b l v t s a w n r d}
    (h : calculate f b l v t s a w=some (n,.due r d)) :
    0<n ∧ s.finalLoss=.yes ∧ s.complete=true ∧
    (∀ x∈s.terms, applies f x=true → s.allowed=false) ∧
    (∃ q, Received (supply f) f.deliveryDue l.goods q ∧
       Received (unit f).acquired.b t l.fromDebtor q ∧ q+n=f.sale.right.b.units) ∧
    Return.Value (Exchange.paid f.sale t l.forSale) f.sale.right.b.units n r a ∧ d=0 := by
  obtain ⟨k,g⟩ := (report ..).mp h
  unfold demand at g
  split at g
  · contradiction
  next ok =>
    split at g
    · contradiction
    next j =>
      have e : 0<n := Nat.pos_of_ne_zero (fun z => ok (.inl z))
      have real : s.finalLoss=.yes := Decidable.byContradiction (fun i => j (.inl i))
      have cnt : received f l t+n=f.sale.right.b.units :=
        Decidable.byContradiction (fun i => j (.inr i))
      obtain ⟨_,c,_,_,_,_,_,_,⟨_,_,price⟩,_,_,_,z⟩ := (Return.due_iff ..).mp g
      obtain ⟨_,_,q,got,p⟩ := (contested _ _ _ _ _ _ e).mp k
      have eq : received f l t=q := Nat.add_right_cancel (cnt.trans p.symm)
      refine ⟨e,real,c,?_,⟨q,got,(received_iff ..).mp eq,p⟩,price,by simpa [Return.sum] using z⟩
      intro x i m
      have y : s.terms.any (applies f)=true := List.any_eq_true.mpr ⟨x,i,m⟩
      cases o : s.allowed
      · rfl
      · have bad := Return.noAccepted _ _ _ _ _ _ _ _ _ _ _ _ _ f.objection g rfl o
        simp [policy,taken,y] at bad
end Dogma.Cession.Shipment
