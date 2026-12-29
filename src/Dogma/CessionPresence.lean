import Dogma.CessionFullList
import Dogma.CessionWarranty



set_option autoImplicit false
namespace Dogma.Cession.Prospect.Live

def appeared (a : Agreement) (d : Description) (xs : List Sale)
    (last t complete : Moment) :=
  if a.agreed.through last && last.through t && last.through complete &&
    a.seller==d.seller && Many.distinct ((stock xs last).map pair)
  then some (selected d (stock xs last)) else none

theorem appears_iff (a d xs last t complete ys) :
    appeared a d xs last t complete=some ys ↔
    a.agreed.through last=true ∧ last.through t=true ∧ last.through complete=true ∧
    a.seller=d.seller ∧ Many.Distinct ((stock xs last).map pair) ∧ selected d (stock xs last)=ys := by
  simp [appeared,Many.distinct_iff,and_assoc]

theorem listed {a d xs last t complete ys} (h : appeared a d xs last t complete=some ys) (x : Sale) :
    x∈ys ↔ x∈xs ∧ x.born.through last=true ∧ Within d x := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (appears_iff ..).mp h
  simp [series_iff,stock_iff,and_assoc]

theorem absent (a d xs last t complete) :
    appeared a d xs last t complete=some [] ↔
    a.agreed.through last=true ∧ last.through t=true ∧ last.through complete=true ∧
    a.seller=d.seller ∧ Many.Distinct ((stock xs last).map pair) ∧
    ∀ x∈xs, Within d x → last.earlier x.born=true := by
  rw [appears_iff]
  have n : selected d (stock xs last)=[] ↔
      ∀ x∈xs, Within d x → last.earlier x.born=true := by
    simp only [selected,List.filter_eq_nil,stock_iff,covers_iff,and_imp]
    constructor
    · intro f x j k
      have q : ¬x.born.through last=true := fun g => f x j g k
      simp only [Moment.through_iff,Moment.before_iff] at q ⊢
      omega
    · intro f x j g k
      have w := f x j k
      simp only [Moment.through_iff,Moment.before_iff] at g w
      omega
  rw [n]

abbrev Payments := List (Item Delivery)

def valid (a : Agreement) (x : Sale) (point complete : Moment) (ps : Payments) :=
  whenAt a x x.born==some point && point.through complete &&
    a.seller != a.buyer && a.buyer != x.right.b.debtor &&
    covers {seller:=a.seller} x && onMoney x.right.b &&
    Trace.ordered ps &&
    ps.all (fun p => p.uid != a.id && p.time != point && p.time.through complete &&
      decide (p.time.earlier point=true → x.born.earlier p.time=true ∧ x.right.b.direct p=true))

def Valid (a : Agreement) (x : Sale) (point complete : Moment) (ps : Payments) :=
  whenAt a x x.born=some point ∧ point.through complete=true ∧
    a.seller≠a.buyer ∧ a.buyer≠x.right.b.debtor ∧
    Within {seller:=a.seller} x ∧ onMoney x.right.b=true ∧ Trace.Admissible ps ∧
    ∀ p∈ps, p.uid ≠ a.id ∧ p.time ≠ point ∧ p.time.through complete=true ∧
      (p.time.earlier point=true → x.born.earlier p.time=true ∧ Qualifies x.right.b p)

theorem valid_iff (a x point complete ps) :
    valid a x point complete ps=true ↔ Valid a x point complete ps := by
  simp only [Valid,valid,covers_iff,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]

def assess (a : Agreement) (x : Sale) (point complete : Moment) (ps : Payments) :=
  if valid a x point complete ps then some (balance x.right.b point ps) else none

theorem checked (a x point complete ps z) :
    assess a x point complete ps=some z ↔
    Valid a x point complete ps ∧ ∃ n, Received x.right.b point ps n ∧ Balances x.right.b.units n z := by
  simp [assess,valid_iff,balance_iff]

theorem exhausted {a x point complete ps z} (h : assess a x point complete ps=some z) :
    z.openAmount=0 ↔ ∃ n, Received x.right.b point ps n ∧ x.right.b.units≤n := by
  obtain ⟨_,n,i,j⟩ := (checked ..).mp h
  rw [← (settle_iff ..).mpr j,exhausted_iff,←(Dogma.received_iff ..).mpr i]
  simp [← Dogma.received_iff]

def status (z : Account) (promised : Nat) :=
  if z.openAmount=0 then Warranty.Condition.absent
  else if z.openAmount<promised then .short (promised-z.openAmount) else .fits

theorem short (z p n) : status z p = .short n ↔
    0<z.openAmount ∧ 0<n ∧ n+z.openAmount=p := by
  unfold status
  (repeat' split) <;> simp_all <;> omega

def remaining (x : Sale) (z : Account) :=
  {x with right:={x.right with b:={x.right.b with units:=z.openAmount}}}

def pass (a : Agreement) (x : Sale) (point complete : Moment) (ps : Payments) (ok : Bool) := do
  let z ← assess a x point complete ps
  let y := remaining x z
  indexed a {seller:=a.seller,key:=some (ref x)} [y] y .one point complete ok true

theorem carries {a x point complete ps ok u}
    (h : pass a x point complete ps ok=some u) :
    ∃ z, assess a x point complete ps=some z ∧
      u.part.acquired.b.units=z.openAmount ∧ 0<z.openAmount ∧
      u.part.acquired.b.units+z.credited=x.right.b.units ∧ u.acquired=⟨a.buyer,point⟩ := by
  obtain ⟨z,k,w⟩ := (Option.bind_eq_some ..).mp h
  obtain ⟨⟨date,_⟩,n,_r,b⟩ := (checked ..).mp k
  obtain ⟨t,g,_,_,_,⟨_,_,_,p,_⟩,⟨_,_,_,_,_,_,_,_,_,part,_⟩,_,l⟩ :=
    (snapshot_iff ..).mp ((indexed_iff ..).mp w).2
  have same : point=t := Option.some.inj (date.symm.trans g)
  have e : u.part.acquired.b.units=z.openAmount := by
    rw [part]
    change min z.openAmount z.openAmount=_
    exact Nat.min_self _
  have pos : 0<z.openAmount := p.2.2.2.1
  exact ⟨z,k,e,pos,by rw [e,Nat.add_comm];exact b.1,by rw [l,same]⟩
end Dogma.Cession.Prospect.Live
