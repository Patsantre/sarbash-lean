import Dogma.ReplaceUnits
set_option autoImplicit false
namespace Dogma.Injury.Replace.Units
inductive Charge where | unitPrice | shipment deriving DecidableEq, Repr
structure Charges where
  freight : Charge
  other : Charge
  deriving DecidableEq, Repr

def each (v : Charge) (q x : Nat) :=
  match v with
  | .unitPrice => q*x
  | .shipment => x

def fees (v : Charges) (q : Nat) (i : Index) (e : Option Elsewhere) :=
  if i.atPlace==i.place then 0 else
    match e with
    | none => 0
    | some a => each v.freight q a.freight + each v.other q a.other

def basis (v : Charges) (unit q : Nat) (i : Index) (a : Option Elsewhere) :=
  gap .buyer (q*unit) (q*i.price) (fees v q i a)
def amount (v : Charges) (f : File) (r : Request) (qs : List Spot) (a : Option Elsewhere) :=
  (select f r .absent qs a).filterMap fun z =>
    z.via.map fun i => (i,basis v f.original.each z.indexed i a)

theorem supports (v f r qs a i n) : (i,n) ∈ amount v f r qs a ↔
    ∃ z ∈ select f r .absent qs a, z.via=some i ∧
      basis v f.original.each z.indexed i a=n := by
  simp only [amount,Forfeit.mapped,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨z,m,_,p,rfl,k⟩
    exact ⟨z,m,p,k⟩
  · rintro ⟨z,m,p,k⟩
    exact ⟨z,m,i,p,rfl,k⟩

theorem alone (f r qs a z i) (m : z ∈ select f r .absent qs a) (p : z.via=some i) :
    i ∈ current (rest f) f.seen qs a ∧ z.replaced=0 ∧
    z.indexed=f.original.duty.units-credit f ∧
    z.additional=gap .buyer (z.indexed*f.original.each) (z.indexed*i.price) (z.indexed*i.costs) := by
  obtain ⟨_,_,_,_,_,_,q,x,h,u⟩ := (selected ..).mp m
  simp [isolated,Defects.if_result] at h
  obtain ⟨_,rfl,rfl⟩ := h
  rcases u with ⟨_,rfl⟩|⟨_,j,w,rfl⟩
  · cases p
  change some j=some i at p
  obtain rfl := Option.some.inj p
  refine ⟨w,rfl,?_,?_⟩
  · simp [calculate,rest]
  · cases e : r.pool <;> simp [calculate,e,sum,rest,gap]

theorem price (c s qs a i q) (h : i ∈ current c s qs a) :
    fees ⟨.unitPrice,.unitPrice⟩ q i a=q*i.costs := by
  obtain ⟨_,p⟩ := currentOrigin _ _ _ _ _ h
  by_cases l : prices c s i.atPlace qs=[]
  · obtain ⟨x,rfl,d,_,_,_,_,_,_,_,_,t,_,e⟩ := (fallback _ _ _ _ _ l _).mp p
    have k : i.atPlace≠i.place := by
      have w := congrArg Index.place e
      exact fun v => d (w.trans v.symm)
    have u := congrArg Index.costs e
    change x.freight+x.other=i.costs at u
    simp [fees,k,each,←u,Nat.mul_add]
  · obtain ⟨t,_,e⟩ := (localPrice _ _ _ _ _ l _).mp p
    have w := congrArg Index.place e
    have y := congrArg Index.costs e
    change i.atPlace=i.place at w
    change 0=i.costs at y
    simp [fees,w,←y]

theorem original (f r qs a i n) :
    (i,n) ∈ amount ⟨.unitPrice,.unitPrice⟩ f r qs a ↔
    ∃ z ∈ select f r .absent qs a, z.via=some i ∧ z.additional=n := by
  rw [supports]
  apply exists_congr;intro z
  apply and_congr_right;intro h
  apply and_congr_right;intro p
  obtain ⟨u,_,_,k⟩ := alone _ _ _ _ _ _ h p
  rw [basis,price _ _ _ _ _ _ u,←k]
end Dogma.Injury.Replace.Units
