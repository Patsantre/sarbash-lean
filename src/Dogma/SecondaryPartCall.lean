import Dogma.SecondaryOpposition



set_option autoImplicit false
namespace Dogma.Secondary.Triangle.PartCall
open Means.Instant

structure Span where
  least : Nat
  most : Nat
  deriving Repr, DecidableEq

def span (total called further paid : Nat) : Span :=
  ⟨min (called-further) paid,min (min called (total-further)) paid⟩



def Allocation (total called further paid k : Nat) :=
  ∃ n, Means.Course total called (min further total) 0 n n ∧ k=min n paid

theorem interval (total called further paid k : Nat) (s : called≤total) :
    Allocation total called further paid k ↔
    (span total called further paid).least≤k ∧ k≤(span total called further paid).most := by
  simp only [Allocation,←Means.path_iff,Means.path,decide_eq_true_eq,span]
  constructor
  · rintro ⟨n,h,rfl⟩;omega
  · intro u;exact ⟨max (called-further) k,by omega,by omega⟩

theorem arithmetic (total called further paid : Nat) (s : called≤total) :
    let z := span total called further paid
    z.least≤z.most ∧ z.most≤called ∧ z.most≤paid ∧ z.most+min further total≤total ∧
    (called=total → z.least=z.most ∧ z.most=min (total-further) paid) ∧
    (further=0 → z.least=z.most ∧ z.most=min called paid) := by
  simp only [span];omega

def coverage (z : Span) (n : Nat) :=
  Evidence.conclude [z.least,z.most] (fun k => decide (0<n ∧ n≤k))

theorem covers (total called further paid n : Nat) (s : called≤total) (b : Bool) :
    (coverage (span total called further paid) n).allows b=true ↔
      ∃ k,Allocation total called further paid k ∧ decide (0<n ∧ n≤k)=b := by
  rw [coverage,Evidence.conclude_iff]
  have h := (arithmetic total called further paid s).1
  constructor
  · rintro ⟨k,t,q⟩
    refine ⟨k,(interval total called further paid k s).mpr ?_,q⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;> omega
  rintro ⟨k,t,q⟩
  have g := (interval total called further paid k s).mp t
  cases b
  · exact ⟨_,List.Mem.head _,by simp at q ⊢;omega⟩
  · exact ⟨_,List.Mem.tail _ (List.Mem.head _),by simp at q ⊢;omega⟩

def allocation (p : Payment) (r : Result) :=
  span r.booked.principalLeft p.x.demand.what.amount (further p) p.actual.what.units

def range (p : Payment) := do
  let r ← hearClaim p.x
  if admissible p && Warning.defaultRoute p.x.file.relation.basis==Warning.Path.recourse then
    some (allocation p r) else none

theorem returned (p z) : range p=some z ↔
    Proper p ∧ Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
      ∃ r,Reviewed p.x r ∧ z=allocation p r := by
  cases g : hearClaim p.x with
  | none => simp [range,g,←hearing]
  | some r =>
    simp [range,g,←hearing,paid,bind,Option.bind,and_assoc]
    intros;exact eq_comm

theorem debt {p z} (h : range p=some z) :
    paidToCreditor p=true ∧ z.least≤z.most ∧ z.most≤p.x.demand.what.amount ∧
    z.most≤p.actual.what.units ∧ z.most≤p.x.file.relation.bound ∧
    ∃ r,Reviewed p.x r ∧ z.most+min (further p) r.booked.principalLeft≤r.booked.principalLeft ∧
      ∀ k,(z.least≤k ∧ k≤z.most ↔ Allocation r.booked.principalLeft
        p.x.demand.what.amount (further p) p.actual.what.units k) := by
  obtain ⟨a,_,r,m,rfl⟩ := (returned ..).mp h
  obtain ⟨_,t,u,_⟩ := bound ((hearing ..).mpr m)
  obtain ⟨x,y,l,e,_⟩ := arithmetic _ _ (further p) p.actual.what.units t
  exact ⟨(direct_iff ..).mpr ((Warning.paid_iff ..).mp a.2.1).2.2.1,x,y,l,
    Nat.le_trans y u,r,m,e,fun k => (interval _ _ _ _ k t).symm⟩

end Dogma.Secondary.Triangle.PartCall
