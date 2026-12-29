import Dogma.BurdenFull


set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace Dogma.Plural.BurdenSeveral.Portions
open External.Schedule ShareBack Fraction Insolvent

def splitLoss (a : Dossier) := if qualifies a then some (figures a) else none
def share (a : Dossier) (p : Person) :=
  (splitLoss a).bind fun z => if p ∈ z.people then some z.each else none
def account (a : Dossier) (p : Person) :=
  if p ≠ a.r.payer ∧ prior a p * (Expense.names a.r).length ≤ (Expense.duty a.r).face
  then (share a p).map (Rational.repay (book a) a.cut p) else none
def collect (a : Dossier) (p : Person) :=
  (account a p).bind fun l =>
    if 0 < (Rational.remains l).total then some (Rational.remains l) else none

theorem split_iff (a z) : splitLoss a=some z ↔ Eligible a ∧ Allocation a z := by
  rw [splitLoss,ite_some_none_eq_some,qualifies_iff]
  exact ⟨fun ⟨g,e⟩ => ⟨g,e ▸ amounts g⟩,fun ⟨g,k⟩ => ⟨g,oneSheet (amounts g) k⟩⟩

theorem preserve (a) (jointRights : External.toAll a.r.x.c=true) :
    (∀ p,initial a.r p=Expense.initial a.r p) ∧ splitLoss a=divide a ∧
    ∀ p,share a p=burden a p ∧ account a p=check a p ∧ collect a p=claim a p := by
  have s : splitLoss a=divide a := by simp only [splitLoss,qualifies,divide,ready,old_iff _ jointRights]
  exact ⟨fun p => by simp only [initial,Expense.initial,old_iff _ jointRights],s,
    fun p => by simp only [collect,account,share,claim,check,burden,s,and_self]⟩

theorem expense {a z} (h : splitLoss a=some z) :
    Many.Distinct z.people ∧ z.each.count=z.people.length ∧
    0<z.each.count ∧ a.r.payer∈z.people ∧ a.endOf.openFor∉z.people ∧
    z.original.total*z.each.count+z.increment.total=z.each.total*z.original.count ∧
    z.each.total*z.people.length+returned a*z.each.count=(Expense.duty a.r).face*z.each.count := by
  obtain ⟨g,q⟩ := (split_iff ..).mp h
  obtain ⟨f,n,v,i⟩ := family g
  have u := oneSheet (amounts g) q
  subst z
  refine ⟨f,rfl,v,i,fun e => ((member ..).mp e).2 rfl,(Risk.combined _ _ _ _ n g.bound).1,?_⟩
  have same : (figures a).people.length=(figures a).each.count := rfl
  rw [same,←Nat.add_mul,q.total]

theorem share_iff {a z} (h : splitLoss a=some z) (p q) :
    share a p=some q ↔ p∈z.people ∧ q=z.each := by
  simp [share,h,ite_some_none_eq_some,eq_comm (a:=z.each)]

theorem ledger_iff {a z} (h : splitLoss a=some z) (p l) :
    account a p=some l ↔ p∈z.people ∧ p≠a.r.payer ∧
      prior a p * z.original.count ≤ z.original.total ∧
      l.gone=z.gone ∧ l.whole=z.each ∧
      Balances z.each.total (back a p*z.each.count) l.parts := by
  have g := (split_iff ..).mp h
  have e := oneSheet (amounts g.1) g.2
  subst z
  unfold account
  split
  · rename_i ok
    constructor
    · intro k
      obtain ⟨v,u,rfl⟩ := Option.map_eq_some.mp k
      obtain ⟨m,rfl⟩ := (share_iff h ..).mp u
      exact ⟨m,ok.1,ok.2,rfl,rfl,(settle_iff ..).mp rfl⟩
    rintro ⟨m,_,_,x,y,q⟩
    refine Option.map_eq_some.mpr ⟨_,(share_iff h ..).mpr ⟨m,rfl⟩,?_⟩
    cases l
    simp only [Rational.Outcome.mk.injEq,Rational.repay]
    exact ⟨x.symm,y.symm,(settle_iff ..).mpr q⟩
  rename_i denied
  exact ⟨by intro k; contradiction, fun k => (denied ⟨k.2.1,k.2.2.1⟩).elim⟩

theorem net_iff {a z} (h : splitLoss a=some z) (p q) :
    collect a p=some q ↔ p∈z.people ∧ p≠a.r.payer ∧
      prior a p * z.original.count ≤ z.original.total ∧
      0<q.total ∧ q.total + back a p * z.each.count = z.each.total ∧
      q.count=z.each.count := by
  simp only [collect,Option.bind_eq_some,ledger_iff h,ite_some_none_eq_some]
  constructor
  · rintro ⟨l,⟨m,v,k,_,w,f⟩,u,rfl⟩
    refine ⟨m,v,k,u,?_,show l.whole.count=z.each.count from congrArg Ratio.count w⟩
    change l.parts.openAmount + back a p * z.each.count = z.each.total
    change 0<l.parts.openAmount at u
    obtain ⟨b,c,e⟩ := f
    omega
  rintro ⟨m,v,k,u,t,c⟩
  refine ⟨⟨z.gone,z.each,⟨back a p*z.each.count,q.total,0⟩⟩,
    ⟨m,v,k,rfl,rfl,(Nat.add_comm _ _).trans t,rfl,Or.inr rfl⟩,u,ratio rfl c.symm⟩

theorem self {a z} (h : splitLoss a=some z) :
    share a a.r.payer=some z.each ∧ collect a a.r.payer=none ∧
    share a a.endOf.openFor=none ∧ collect a a.endOf.openFor=none := by
  obtain ⟨_,_,_,p,f,_⟩ := expense h
  refine ⟨(share_iff h ..).mpr ⟨p,rfl⟩,?_,?_,?_⟩
  · cases g : collect a a.r.payer with
    | none => rfl
    | some q => exact (((net_iff h ..).mp g).2.1 rfl).elim
  · cases g : share a a.endOf.openFor with
    | none => rfl
    | some q => exact (f ((share_iff h ..).mp g).1).elim
  · cases g : collect a a.endOf.openFor with
    | none => rfl
    | some q => exact (f ((net_iff h ..).mp g).1).elim




theorem same {a b : Dossier} (u : Eligible a) (v : Eligible b)
    (r : origin a.r=origin b.r)
    (e : a.endOf=b.endOf) (t : a.cut=b.cut) :
    splitLoss a=splitLoss b ∧ ∀ p,share a p=share b p ∧ account a p=account b p ∧
      collect a p=collect b p := by
  have sameBook : book a=book b := by rw [book,book,r,e]
  have payer : a.r.payer=b.r.payer := congrArg Entry.payer r
  have k : Expense.duty a.r=Expense.duty b.r := congrArg (fun x => x.b.file) r
  have size : Expense.names a.r=Expense.names b.r := by simp only [Expense.names,k]
  have eq : splitLoss a=splitLoss b := by
    simp only [splitLoss,(qualifies_iff ..).mpr u,(qualifies_iff ..).mpr v,if_true,
      figures,Expense.unit,sameBook,r,k,size,t]
  exact ⟨eq,fun p => by simp only [collect,account,share,eq,prior,sameBook,t,payer,k,size,and_self]⟩

end Dogma.Plural.BurdenSeveral.Portions
