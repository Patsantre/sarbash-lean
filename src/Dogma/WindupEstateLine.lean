import Dogma.WindupCommon



set_option autoImplicit false
namespace Dogma.Windup.Pool
open Order (Estate events requested given distribution projection)

def different (q : Book) (x : Item Delivery) :=
  (q.obligation.deal,q.obligation.key)≠(x.deal,x.what.forKey)

instance (q x) : Decidable (different q x) := by unfold different; infer_instance

def settled (e : Estate) (q : Book) :=
  let x := e.property.transfer
  let b := q.obligation
  let a := atClose q
  q.entry==e.entry && valid q && e.entry.entity==b.debtor &&
    b.conduct==.doAct && b.object==.money e.unit &&
    a.openAmount==0 && a.extra==0 && Trace.ordered (q.settled++[x]) && decide (different q x)

def Settled (e : Estate) (q : Book) :=
  let x := e.property.transfer
  q.entry=e.entry ∧ Record q ∧ q.obligation.debtor=e.entry.entity ∧
    q.obligation.conduct=.doAct ∧ q.obligation.object=.money e.unit ∧
    (atClose q).credited=q.obligation.units ∧ (atClose q).extra=0 ∧
    Trace.Admissible (q.settled++[x]) ∧ different q x

theorem cleared (q) : (atClose q).openAmount=0 ↔ (atClose q).credited=q.obligation.units := by
  have h : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
    ((settle_iff ..).mp rfl).1
  omega

theorem settled_iff (e q) : settled e q=true ↔ Settled e q := by
  simp only [settled,Settled,Bool.and_eq_true,beq_iff_eq,records,cleared,
    Trace.ordered_iff,decide_eq_true_eq,and_assoc]
  rw [eq_comm (a:=e.entry.entity)]

theorem previous (e q) (h : distribution e=true) :
    (q.entry=e.entry ∧ asset q (projection e q) e.unit=true) ↔
      Settled e q ∧ e.property.transfer.deal=q.obligation.deal := by
  obtain ⟨t,g,v,r,u,p,c,k⟩ := (Order.distributedTo ..).mp h
  rw [completed] at c
  rw [distributed]
  simp only [Distributed,projection,Settled,different]
  constructor
  · rintro ⟨a,rec,d,o,w,b,z,_,m,_,_,_,n,_,_,_,_,_,l⟩
    rw [a] at d
    exact ⟨⟨a,rec,d.symm,l,o,(cleared _).mp b,w,z,
      fun eq => n (congrArg Prod.snd eq.symm)⟩,m⟩
  rintro ⟨⟨a,rec,d,l,o,b,w,z,n⟩,m⟩
  have y : e.property.transfer.what.forKey≠q.obligation.key := by
    intro same
    exact n (by rw [m,same])
  refine ⟨a,rec,by rw [a,d],o,w,(cleared _).mpr b,z,by rw [a];exact t,m,
    by rw [g,d],by rw [d];exact v,r,y,by rw [u,o],p,by rw [b],by rw [a];exact c,
    by rw [a];exact k,l⟩

def ready (e : Estate) :=
  e.complete==Evidence.yes && distribution e &&
    Many.distinct (e.claims.map fun q => (q.obligation.deal,q.obligation.key)) &&
    Many.distinct ((events e).map Item.uid) && Many.distinct ((events e).map Item.time) &&
    e.claims.all (settled e) &&
    requested e.claims+e.property.transfer.what.units==e.property.cash

def Clear (e : Estate) :=
  e.complete=.yes ∧ distribution e=true ∧
    Many.Distinct (e.claims.map fun q => (q.obligation.deal,q.obligation.key)) ∧
    Many.Distinct ((events e).map Item.uid) ∧ Many.Distinct ((events e).map Item.time) ∧
    (∀ q ∈ e.claims,Settled e q) ∧
    requested e.claims+e.property.transfer.what.units=e.property.cash

theorem exact (e) : ready e=true ↔ Clear e := by
  simp [ready,Clear,List.all_eq_true,settled_iff,Many.distinct_iff,and_assoc]

theorem same (e) : Order.ready e=true ↔
    ready e=true ∧ ∀ q ∈ e.claims,e.property.transfer.deal=q.obligation.deal := by
  simp only [exact,Clear,Order.ready,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,
    List.all_eq_true,and_assoc]
  constructor
  · rintro ⟨a,d,n,i,t,f,g⟩
    have w := fun q m => (previous _ _ d).mp (f q m)
    exact ⟨a,d,n,i,t,fun q m => (w q m).1,g,fun q m => (w q m).2⟩
  rintro ⟨a,d,n,i,t,f,g,w⟩
  exact ⟨a,d,n,i,t,fun q m => (previous _ _ d).mpr ⟨f q m,w q m⟩,g⟩
end Dogma.Windup.Pool
