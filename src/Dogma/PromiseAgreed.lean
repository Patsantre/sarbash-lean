import Dogma.PromiseSignature


set_option autoImplicit false
namespace Dogma.Personal.Promise.Triangle.Agreed
open Backing.Schedule (Plan order answer)
open Receipts (History View)
def accepts (o : Writing) (p : Plan) (t : Moment) :=
  let b := basis o
  matchesPrice b p && b==o.giver.terms && o.beneficiary.who==p.price.creditor &&
  o.giver.who==b.third && distinct p.price.debtor p.price.creditor b.third &&
  b.formation==p.contract.concluded && (date o).through t &&
  b.deed != p.price.key && b.deed != p.goods.key && b.consideration==0 &&
  (b.limit.getD 1 != 0)

def examine (o : Writing) (p : Plan) (t : Moment) :=
  if accepts o p t then answer p (clause o) t else none

theorem early (o p t b z) : review o p t=some (b,z) ↔
    (date o).through p.contract.concluded=true ∧ examine o p t=some (b,z) := by
  have same : signed o p=accepts o p p.contract.concluded := rfl
  unfold review examine
  rw [same]
  by_cases h : answer p (clause o) t=some (b,z)
  · obtain ⟨_,u,_⟩ := (Backing.Schedule.result ..).mp h
    obtain ⟨_,_,_,y,_⟩ := ((Receipts.evaluate_iff ..).mp u).1
    change p.contract.concluded.through t=true at y
    have k : (date o).through p.contract.concluded=true → (date o).through t=true := by
      simp only [Moment.through_iff] at y ⊢;omega
    by_cases d : (date o).through p.contract.concluded=true
    · simp [accepts,d,k d]
    · simp [accepts,d]
  split <;> split <;> simp [h]

theorem swapped (o p t) : examine (exchange o) p t=examine o p t := by
  have h : date (exchange o)=date o := opposite ..
  simp [examine,accepts,clause,instrument,h]
  rfl

theorem motives (o p t m x) :
    examine {o with motive:=m,side:=x} p t=examine o p t := rfl

theorem agreement (o p t b z) (h : examine o p t=some (b,z)) :
    (basis o)=o.giver.terms ∧ o.beneficiary.who=p.price.creditor ∧
    o.giver.who=(basis o).third ∧ o.giver.who≠p.price.debtor ∧
    o.giver.who≠o.beneficiary.who ∧ (basis o).consideration=0 ∧
    (basis o).principal=p.price ∧ (date o).through t=true := by
  unfold examine at h
  split at h
  · rename_i q
    simp only [accepts,matchesPrice,distinct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at q
    obtain ⟨j,_,_,_,_,g,d,i,s,v,_,_,u,_,_,n,_⟩ := q
    exact ⟨g,d,i,i ▸ Ne.symm s,by rw [i,d];exact Ne.symm v,n,j,u⟩
  contradiction

theorem own (o p t b z r) (h : examine o p t=some (b,z)) (q : z.request=some r) :
    b=false ∧ r.k=o.beneficiary.who ∧ r.p=o.giver.who ∧
    r.p≠p.price.debtor ∧ r.k≠r.p ∧ r.instrument=(basis o).deed ∧
    r.principal=p.price.key ∧ r.asset=.money p.currency ∧
    ∃ n, Received p.price t p.paid n ∧ n<p.price.units ∧
      0<r.qty ∧ r.qty=min (p.price.units-n) ((basis o).limit.getD (p.price.units-n)) := by
  obtain ⟨_,a,k,u,v,_,j,_⟩ := agreement _ _ _ _ _ h
  unfold examine at h
  split at h <;> try contradiction
  have m := (Backing.Schedule.remaining _ _ _ _ _ h _ q).1
  obtain ⟨_,s,_⟩ := (Backing.Schedule.result ..).mp h
  obtain ⟨n,pay,_,low,pos,rfl⟩ := (Receipts.stillDue _ _ _ _ _ _ _ s).mp q
  refine ⟨m,?_,k.symm,by rw [k] at u;exact u,?_,rfl,rfl,rfl,n,pay,low,pos,?_⟩
  · change (basis o).principal.creditor=o.beneficiary.who
    rw [a,j]
  · change (basis o).principal.creditor≠(basis o).third
    rw [j,← a,← k];exact Ne.symm v
  change min _ (((basis o).limit.map (·-0)).getD _) = _
  simp [Backing.Schedule.file]

theorem complete (o p t) : (∃ b z, examine o p t=some (b,z)) ↔
    accepts o p t=true ∧ order p t=true ∧ History (account p) p.currency t p.paid := by
  simp only [← Receipts.check,examine,answer,Receipts.evaluate,account]
  cases accepts o p t <;> cases order p t <;>
    cases Receipts.matchesDebt (Backing.Schedule.file p) p.currency t p.paid <;> simp

theorem exactAmount (o p t b z) (h : examine o p t=some (b,z)) (r : Suit) :
    z.request=some r ↔ OwesUnder o p t r := by
  constructor
  · intro k
    obtain ⟨_,a,w,_,_,x,y,u,n,i,j,_,l⟩ := own _ _ _ _ _ _ h k
    obtain ⟨_,c,e,_⟩ := agreement _ _ _ _ _ h
    rw [← received_iff] at i
    dsimp [OwesUnder]
    rw [i]
    exact ⟨j,by cases r; simp_all only [Suit.mk.injEq]⟩
  rintro ⟨lower,rfl⟩
  unfold examine at h
  split at h <;> try contradiction
  rename_i g
  obtain ⟨l,u,_⟩ := (Backing.Schedule.result ..).mp h
  have z0 := unpaid p t l lower
  have q := (Receipts.evaluate_iff ..).mp u
  obtain ⟨k,v,_,_,_⟩ := q.1
  simp only [accepts,matchesPrice,distinct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at g
  obtain ⟨j,_,_,_,_,_,_,_,a,d,m,_,e,_,_,_,r⟩ := g
  have f : (date o).through t=true := e
  have w : (date o).day≤t.day := by rw [Moment.through_iff] at f;omega
  apply (Receipts.stillDue _ _ _ _ _ _ _ u).mpr
  refine ⟨volume p.price t p.paid,(received_iff ..).mp rfl,?_,lower,?_,?_⟩
  · refine ⟨?_,?_,f,z0,w,rfl,rfl,rfl,fun _ => ⟨k,v,Nat.sub_le ..⟩,?_,?_,Or.inl ?_⟩
    · simp [Founded,clause,instrument,Defined,contract,j,a,d,m]
    · simp [clause,instrument,included,agreed,related,refers,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
    · simp [clause,instrument,j,account,Backing.Schedule.file,Receipts.remaining,List.isEmpty,List.contains]
  · change 0<min (p.price.units-volume p.price t p.paid)
      (((basis o).limit.map (·-0)).getD (p.price.units-volume p.price t p.paid))
    cases v0 : (basis o).limit <;> simp [v0] at r ⊢ <;> omega
  · simp [clause,instrument,amount,prepare,account,Backing.Schedule.file,j]

theorem demand (o p t r) :
    (∃ b z, examine o p t=some (b,z) ∧ z.request=some r) ↔
    accepts o p t=true ∧ order p t=true ∧
    History (account p) p.currency t p.paid ∧ OwesUnder o p t r := by
  constructor
  · rintro ⟨b,z,u,h⟩
    obtain ⟨a,k,v⟩ := (complete ..).mp ⟨b,z,u⟩
    exact ⟨a,k,v,(exactAmount _ _ _ _ _ u _).mp h⟩
  rintro ⟨a,k,v,h⟩
  obtain ⟨b,z,u⟩ := (complete ..).mpr ⟨a,k,v⟩
  exact ⟨b,z,u,(exactAmount _ _ _ _ _ u _).mpr h⟩

end Dogma.Personal.Promise.Triangle.Agreed
