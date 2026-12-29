import Dogma.WindupEstateFund



set_option autoImplicit false
namespace Dogma.Windup.Pool
open Order (Estate requested given)

def winding (e : Estate) (c s : Moment) (absent : Evidence) :=
  e.complete==.yes && e.entry.kind==.liquidation &&
  ordinary e.entry c s absent==.ended &&
  Many.distinct (e.claims.map fun q => (q.obligation.deal,q.obligation.key)) &&
  Many.distinct ((e.claims.bind Book.settled).map Item.uid) &&
  Many.distinct ((e.claims.bind Book.settled).map Item.time) &&
  (e.claims.all fun q => q.entry==e.entry && valid q && q.obligation.debtor==e.entry.entity &&
    q.obligation.conduct==.doAct && q.obligation.object==.money e.unit && (atClose q).extra==0) &&
  given e.claims==e.property.cash

def Exhausted (e : Estate) (c s : Moment) (absent : Evidence) :=
  e.complete=.yes ∧ e.entry.kind=.liquidation ∧ Closed e.entry c s ∧ absent=.yes ∧
  Many.Distinct (e.claims.map fun q => (q.obligation.deal,q.obligation.key)) ∧
  Many.Distinct ((e.claims.bind Book.settled).map Item.uid) ∧
  Many.Distinct ((e.claims.bind Book.settled).map Item.time) ∧
  (∀ q ∈ e.claims,q.entry=e.entry ∧ Record q ∧ q.obligation.debtor=e.entry.entity ∧
    q.obligation.conduct=.doAct ∧ q.obligation.object=.money e.unit ∧ (atClose q).extra=0) ∧
  given e.claims=e.property.cash

theorem exhausted (e c s a) : winding e c s a=true ↔ Exhausted e c s a := by
  simp [winding,Exhausted,normal,records,Many.distinct_iff,List.all_eq_true,and_assoc]

def restOf (qs : List Book) := qs.foldr (fun q n => (atClose q).openAmount+n) 0

theorem balance (qs) : given qs+restOf qs=requested qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have g : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
      ((settle_iff ..).mp rfl).1
    change (atClose q).credited + given qs + ((atClose q).openAmount+restOf qs)=
      q.obligation.units+requested qs
    omega

def closedBook (e c s a) :=
  if winding e c s a then
    some (restOf e.claims,e.claims.map fun q =>
      (q.obligation.deal,q.obligation.key,q.obligation.creditor,(atClose q).openAmount))
  else none

theorem ledger (e c s a n rows) : closedBook e c s a=some (n,rows) ↔
    Exhausted e c s a ∧ e.property.cash+n=requested e.claims ∧
    rows=e.claims.map fun q =>
      (q.obligation.deal,q.obligation.key,q.obligation.creditor,(atClose q).openAmount) := by
  rw [←exhausted]
  cases h : winding e c s a with
  | false => simp [closedBook,h]
  | true =>
    have b := balance e.claims
    have g := ((exhausted ..).mp h).2.2.2.2.2.2.2.2
    simp only [closedBook,h,if_true,Option.some.injEq,Prod.mk.injEq,true_and]
    exact ⟨fun ⟨_k,j⟩ => ⟨by omega,j.symm⟩,fun ⟨_k,j⟩ => ⟨by omega,j.symm⟩⟩

theorem unpaid {e c s a n rows} (p : closedBook e c s a=some (n,rows)) (b k w m) :
    (b,k,w,m) ∈ rows ↔ ∃ q ∈ e.claims,q.obligation.deal=b ∧
      q.obligation.key=k ∧ q.obligation.creditor=w ∧ writeOff q .debtor c s a=some m := by
  obtain ⟨h,_,rfl⟩ := (ledger ..).mp p
  obtain ⟨_,_,f,rfl,_,_,_,u,_⟩ := h
  have j (q) (l : q ∈ e.claims) : writeOff q .debtor c s .yes=some (atClose q).openAmount := by
    obtain ⟨r,v,d,_⟩ := u q l
    simp [writeOff,records,v,r,Mortal.party,d,normal,f,rest]
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨q,y,d,g,k,l⟩
    exact ⟨q,y,d,g,k,by rw [j q y,l]⟩
  rintro ⟨q,y,d,g,k,l⟩
  exact ⟨q,y,d,g,k,Option.some.inj ((j q y).symm.trans l)⟩

theorem noPayment {e c s a n rows} (p : closedBook e c s a=some (n,rows)) : ready e=false :=
  noSurplus (Nat.le_of_eq ((ledger ..).mp p).1.2.2.2.2.2.2.2.2.symm)
end Dogma.Windup.Pool
