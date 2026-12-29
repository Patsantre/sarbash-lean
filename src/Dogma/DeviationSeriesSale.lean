import Dogma.DeviationSeries
set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice.Series
open DeviationBasis



def saleRows (h : Story) (x : Harm) : Story :=
  {h with xs:=primary (obligation h x) h.xs}

theorem conserved (h x e) (ok : Checked h x e) (t : Moment) :
    volume h.order.lot t (saleRows h x).xs=volume h.order.lot t h.xs ∧
    volume h.order.cash t (saleRows h x).xs=volume h.order.cash t h.xs :=
  ⟨unchanged _ _ _ _ ok.1.2.2.2.1,unchanged _ _ _ _ ok.1.2.2.2.2.1⟩

def limit (d : File) (h : Story) (v : Version) (x : Harm) (r : Remedy) :
    Option Batch.Position := do
  if !h.valid then none else
  let g ← basis d h.point v (measure r)
  Batch.view .author r (sale h g r) (saleRows h x).xs h.cut

def Limit (d : File) (h : Story) (v : Version) (x : Harm) (r : Remedy) (a : Batch.Position) :=
  h.valid = true ∧
  ∃ g, Based d h.point v (measure r) g ∧ Batch.Compatible h.order (saleRows h x).xs h.cut ∧
    ∃ z : Batch.Totals, Received h.order.lot h.cut (saleRows h x).xs z.taken ∧
    Received h.order.cash h.cut (saleRows h x).xs z.paid ∧
    Batch.protect .author r (sale h g r) z h.cut = a

theorem limit_iff (d h v x r a) : limit d h v x r=some a ↔ Limit d h v x r a := by
  cases w : h.valid <;>
    simp [limit,Limit,w,bind,Option.bind_eq_some,basis_iff,Batch.reading_iff]
  rfl

def goods (h : Story) (n : Nat) : Petition := ⟨Batch.goodsClaim h.order n, none⟩

def trial (d : File) (h : Story) (v : Version) (x : Harm) (a : Petition) :
    Option Batch.Answer := do
  if !h.valid then none else
  let g ← basis d h.point v (court a.claim.side)
  let o ← trialOrder d h v a
  Batch.sue .accepted o (courtRule g) (saleRows h x).xs h.cut {} a.claim a.hold

theorem trial_iff (d h v x a) :
    trial d h v x a=some .pass ↔
    h.valid=true ∧ ∃ g, Based d h.point v (court a.claim.side) g ∧
      ∃ o, InForce d h v a o ∧ MaySue (saleRows h x) a g o := by
  cases k : h.valid <;>
    simp [trial,k,bind,Option.bind_eq_some,basis_iff,trialOrder_iff,Batch.sue_iff,
      Batch.Passes,Batch.basedOnAcceptance,barrier_iff,MaySue,saleRows]

def buyer (d : File) (h : Story) (v : Version) (x : Harm) (n : Nat) := trial d h v x (goods h n)
def CanAsk (d : File) (h : Story) (v : Version) (x : Harm) (n : Nat) :=
  h.valid=true ∧ ∃ g, Based d h.point v (court .buyer) g ∧
    ∃ o, InForce d h v (goods h n) o ∧ MaySue (saleRows h x) (goods h n) g o

theorem buyer_iff (d h v x n) : buyer d h v x n=some .pass ↔ CanAsk d h v x n :=
  trial_iff d h v x (goods h n)

theorem noSideEffect (d h v x r n) (same : (saleRows h x).xs=h.xs) :
    limit d h v x r=position d h v r ∧
    buyer d h v x n=DeviationBasis.hearing d h v (goods h n) := by
  simp [limit,buyer,position,trial,DeviationBasis.hearing,same]

def attached (d : File) (h : Story) (v : Version) (u : Notice) := do
  let g ← basis d h.point v (measure u.choice.action)
  let l ← basis d h.point v loss
  some (u.harm.missed.through u.choice.declaration.time && acts h u g &&
    connects u.choice.action (enact (.attach v.attachment) l))

theorem attached_iff (d h v u) : attached d h v u=some true ↔ Cites d h v u := by
  simp only [attached,bind,Option.bind_eq_some,Option.some.injEq,basis_iff,
    Bool.and_eq_true,acts_iff,connects_iff,and_assoc,Cites]
  constructor
  · rintro ⟨g,a,l,b,c⟩
    exact ⟨g,l,a,b,c⟩
  · rintro ⟨g,l,a,b,c⟩
    exact ⟨g,a,l,b,c⟩

theorem oldLink (d h v u n) (x : debt h u=some n) :
    attached d h v u=reference d h v u := by
  simp only [attached,reference,damages,x,bind,Option.bind]
  cases basis d h.point v (measure u.choice.action) <;> cases basis d h.point v loss <;> rfl

end Dogma.Exchange.DeviationPrice.Series
