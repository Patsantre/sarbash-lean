import Dogma.WindupLiquidity
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Windup.Order
structure Estate where
  entry : Entry
  unit : Key
  claims : List Book
  property : Property
  complete : Evidence
  deriving Repr, DecidableEq

def events (e : Estate) :=
  e.claims.bind Book.settled ++ [e.property.transfer]

def requested (qs : List Book) :=
  qs.foldr (fun q n => q.obligation.units+n) 0

def given (qs : List Book) :=
  qs.foldr (fun q n => (atClose q).credited+n) 0

def projection (e : Estate) (q : Book) :=
  {e.property with cash:=q.obligation.units+e.property.transfer.what.units}

def distribution (e : Estate) :=
  let x := e.property.transfer
  x.time.earlier e.entry.when && x.what.giver==e.entry.entity &&
  x.what.recipient != e.entry.entity && decide (x.what.recipient ∈ e.property.shareholders) &&
  x.what.object==.money e.unit && decide (0<x.what.units) &&
  status e.entry e.entry.when e.entry.known==.ended && e.entry.kind==.liquidation

theorem distributedTo (e : Estate) : distribution e=true ↔
    e.property.transfer.time.earlier e.entry.when=true ∧
    e.property.transfer.what.giver=e.entry.entity ∧
    e.property.transfer.what.recipient≠e.entry.entity ∧
    e.property.transfer.what.recipient ∈ e.property.shareholders ∧
    e.property.transfer.what.object=.money e.unit ∧ 0<e.property.transfer.what.units ∧
    status e.entry e.entry.when e.entry.known=.ended ∧ e.entry.kind=.liquidation := by
  simp [distribution,and_assoc]

def ready (e : Estate) :=
  e.complete==Evidence.yes && distribution e &&
    Many.distinct (e.claims.map fun q => (q.obligation.deal,q.obligation.key)) &&
    Many.distinct ((events e).map Item.uid) && Many.distinct ((events e).map Item.time) &&
    (e.claims.all fun q => q.entry==e.entry && asset q (projection e q) e.unit) &&
    requested e.claims+e.property.transfer.what.units==e.property.cash

theorem each (e q) (h : ready e=true) (k : q ∈ e.claims) :
    q.entry=e.entry ∧ Record q ∧ q.obligation.debtor=e.entry.entity ∧
    (atClose q).credited=q.obligation.units ∧ (atClose q).extra=0 ∧
    writeOff q .debtor e.entry.when e.entry.known .yes=some 0 ∧
    ∀ x ∈ q.settled, x.time.earlier e.property.transfer.time=true ∧
      x.uid≠e.property.transfer.uid := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc] at h
  obtain ⟨a,b⟩ := h.2.2.2.2.2.1 q k
  obtain ⟨r,t,_,u,w,_⟩ := (distributed ..).mp b
  obtain ⟨v,_,x⟩ := surplus _ _ _ b
  have z : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
    (settle_iff ..).mp rfl |>.1
  rw [w,Nat.add_zero] at z
  rw [a] at t x
  exact ⟨a,r,t.symm,z,u,x,v⟩

theorem account (e) (h : ready e=true) :
    e.complete=.yes ∧ Many.Distinct ((events e).map Item.uid) ∧
    Many.Distinct ((events e).map Item.time) ∧
    requested e.claims=given e.claims ∧
    given e.claims+e.property.transfer.what.units=e.property.cash ∧
    e.property.transfer.what.recipient ∈ e.property.shareholders ∧
    e.property.transfer.time.earlier e.entry.when=true := by
  have eq (qs : List Book) (u : ∀ q ∈ qs,q ∈ e.claims) : requested qs=given qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have a := (each e q h (u _ (List.mem_cons_self _ _))).2.2.2.1
      change q.obligation.units+requested qs=(atClose q).credited+given qs
      rw [a,ih (fun x k => u x (List.mem_cons_of_mem _ k))]
  have g := eq e.claims (fun _ k => k)
  simp only [ready,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,List.all_eq_true,and_assoc] at h
  obtain ⟨s,n,_,j,w,_,t⟩ := h
  obtain ⟨d,_,_,f,_⟩ := (distributedTo ..).mp n
  exact ⟨s,j,w,g,g ▸ t,f,d⟩
end Dogma.Windup.Order
