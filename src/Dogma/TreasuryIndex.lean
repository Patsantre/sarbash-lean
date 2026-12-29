import Dogma.TreasuryRecord



set_option autoImplicit false
namespace Dogma.Edict.Treasury.Record.Index

structure Expense where
  instrument : Order
  kind : Head
  item : Redress.Loss
  party : Person
  publicSide : Person
  deriving DecidableEq, Repr

def entry (a : Claim) : Expense := ⟨orderOf a,a.head,a.cost,a.claimant,a.respondent⟩

structure Register where
  complete : Evidence
  losses : List Expense
  money : List (Item Delivery)

def find (r : Register) (deal : Deal) (k : Key) :=
  r.losses.filter fun g => g.item.deal==deal && g.item.id==k

def fixed (r : Register) (a : Claim) :=
  r.complete==Evidence.yes && a.cost.deal==(orderOf a).target.deal &&
    find r a.cost.deal a.cost.id==[entry a]

def linked (r : Register) (v : Reading) (a : Claim) (d : Decision) (m : Option Petition)
    (t : Moment) (u y : Evidence) :=
  (chapter a t,cash a t r.money,
    if fixed r a && documents a d m t then some (branches v a t u y r.money) else none)

theorem branches_iff (r v a d m t u y result) :
    (linked r v a d m t u y).2.2=some result ↔ fixed r a=true ∧
    (examine v a d m t u y r.money).2.2=some result := by
  cases k : fixed r a <;> cases h : documents a d m t <;> simp [linked,k,h,examine]

theorem unique (r : Register) (a b : Claim) (h : fixed r a=true) (j : fixed r b=true)
    (deal : a.cost.deal=b.cost.deal) (key : a.cost.id=b.cost.id) :
    orderOf a=orderOf b ∧ a.head=b.head ∧ a.cost=b.cost ∧ a.claimant=b.claimant ∧
    a.respondent=b.respondent := by
  simp only [fixed,Bool.and_eq_true,beq_iff_eq] at h j
  have q := h.2
  rw [deal,key,j.2] at q
  simpa [entry] using (List.cons.inj q).1.symm

def Granted (r : Register) (v : Reading) (a : Claim) (d : Decision) (m : Option Petition)
    (t : Moment) (u y : Evidence) (n : Nat) :=
  ∃ z, (linked r v a d m t u y).2.2=some z ∧ (true,true,some n) ∈ z

theorem same (r v a d m t u y n v' b d' m' u' y' n')
    (h : Granted r v a d m t u y n) (j : Granted r v' b d' m' t u' y' n')
    (deal : a.cost.deal=b.cost.deal) (key : a.cost.id=b.cost.id) :
    d.act=d'.act ∧ a.cost=b.cost ∧ a.claimant=b.claimant ∧
    (∃ k, cash a t r.money=some k ∧ cash b t r.money=some k ∧ n=a.cost.units-k) ∧ n=n' := by
  obtain ⟨z,h,i⟩ := h
  obtain ⟨w,j,o⟩ := j
  obtain ⟨p,x⟩ := (branches_iff ..).mp h
  obtain ⟨q,f⟩ := (branches_iff ..).mp j
  obtain ⟨g,_,e,s,_⟩ := unique r a b p q deal key
  obtain ⟨_,_,ha,c,⟨k,b1,b2⟩,_⟩ := verified _ _ _ _ _ _ _ _ _ _ _ ⟨_,x,i⟩
  obtain ⟨_,_,hb,c',⟨l,b3,b4⟩,_⟩ := verified _ _ _ _ _ _ _ _ _ _ _ ⟨_,f,o⟩
  have ab : a.caseFile.debt=b.caseFile.debt := by
    rw [← ((challenge ..).mp ha).2.1,← ((challenge ..).mp hb).2.1,g]
  have ab' : named a=named b := by simp only [named,event,g,e,s]
  have eq : k=l := by
    simp only [cash] at b1 b3
    split at b1 <;> try contradiction
    split at b3 <;> try contradiction
    simp only [payments,ab',ab,e] at b1 b3
    exact Option.some.inj (b1.symm.trans b3)
  exact ⟨c.trans (g.trans c'.symm),e,s,⟨k,b1,by rwa [eq],b2⟩,by rw [b2,b4,eq,e]⟩
end Dogma.Edict.Treasury.Record.Index
