import Dogma.RemedyClass


set_option autoImplicit false
namespace Dogma.Guarantee.Main.Scope
deriving instance DecidableEq for Provision
variable {K : Type} [DecidableEq K]
def assess (x : Matter K) (m : Item Motion) (table : Option (List (Provision K)))
    (r : Provision K) (f : Funding) (n : Nat) :=
  if (consult x m table).any (fun rs => decide (r ∈ rs)) then
    possible (project x .works) m.what (some (rule r .works)) (some f) n
  else none
def Picked (x : Matter K) (m : Item Motion) (table : Option (List (Provision K)))
    (r : Provision K) :=
  refer x m=some (address x) ∧ (∃ rs, table=some rs ∧ r ∈ rs) ∧
    r.kind=x.kind ∧ r.breach=x.breach ∧ r.relief=m.what.relief
theorem picked (x : Matter K) (m table r) :
    (consult x m table).any (fun rs => decide (r ∈ rs))=true ↔ Picked x m table r := by
  unfold Picked
  rw [←source]
  cases consult x m table <;> simp [Option.any]
theorem suitable {x : Matter K} {m table r} (a : Picked x m table r) (tag) :
    applicable (project x tag) m.what (rule r tag)=true := by
  obtain ⟨g,_,_,b,c⟩ := a
  have k := ((Initiative.Limit.covered ..).mp (((routed ..).mp g).1 tag)).1
  obtain ⟨_,_,_,_,d,t,i,j,y,q,_⟩ := (Initiative.start_iff ..).mp k
  exact (rule_iff ..).mpr ⟨rfl,b,c,t.trans d,i,j,y,q⟩
theorem calculated (x : Matter K) (m table r f n z) :
    assess x m table r f n=some z ↔
    Picked x m table r ∧ f.refund=x.back.uid ∧ f.principal=x.sent.text.parties.principal ∧
    n≤r.available ∧ n≤x.back.what.amount ∧
    z=⟨x.payment.what.units-x.back.what.amount,n,x.back.what.amount-n,extra f⟩ := by
  unfold assess
  split
  · rename_i h
    have a := (picked ..).mp h
    have g := ((Initiative.Limit.covered ..).mp (((routed ..).mp a.1).1 .works)).1
    obtain ⟨b,c,_⟩ := (Initiative.start_iff ..).mp g
    simp [result,facts,a,b,c,suitable a,and_assoc]
    all_goals rfl
  · rename_i h
    simp [mt (picked ..).mpr h]
theorem noDuplicate {x : Matter K} {m table r f n z} (a : assess x m table r f n=some z) :
    z.fromMain+z.special=x.back.what.amount ∧
      z.bank+z.fromMain+z.special=x.payment.what.units := by
  unfold assess at a
  split at a
  · obtain ⟨p,q,_⟩ := once _ _ _ _ _ _ a
    exact ⟨p,q⟩
  · cases a

structure Repayment where
  motion : Key
  refund : Key
  transfer : Delivery
  received : Bool
def used (x : Matter K) (m : Item Motion) (e : Item Repayment) :=
  let w := e.what.transfer
  e.deal==x.debt.deal && e.what.motion==m.uid && e.what.refund==x.back.uid &&
  w.forKey==x.debt.key && w.giver==x.debt.creditor && w.recipient==x.debt.debtor &&
  w.object==.money x.currency && decide (0<w.units) && e.what.received &&
  m.time.earlier e.time && e.time.through x.cut &&
  EventKeys.distinct [x.claim.uid,x.payment.uid,x.back.uid,m.uid,e.uid]
def credit (x : Matter K) (m : Item Motion) (table : Option (List (Provision K)))
    (r : Provision K) (f : Funding) (e : Item Repayment) :=
  if used x m e then assess x m table r f e.what.transfer.units else none
theorem byReceipt (x : Matter K) (m table r f e z) :
    credit x m table r f e=some z ↔ used x m e=true ∧
    assess x m table r f e.what.transfer.units=some z := by
  cases h : used x m e <;> simp [credit,h]
theorem paidOnce (x : Matter K) (m table r f e z) (p : credit x m table r f e=some z) :
    z.fromMain=e.what.transfer.units ∧ z.fromMain+z.special=x.back.what.amount ∧
      z.bank+z.fromMain+z.special=x.payment.what.units ∧
      m.time.earlier e.time=true ∧ e.time.through x.cut=true := by
  obtain ⟨h,d⟩ := (byReceipt ..).mp p
  obtain ⟨a,b⟩ := noDuplicate d
  have i := (calculated ..).mp d
  simp only [used,Bool.and_eq_true,and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,u,v,_⟩ := h
  exact ⟨by rw [i.2.2.2.2.2],a,b,u,v⟩
end Dogma.Guarantee.Main.Scope
