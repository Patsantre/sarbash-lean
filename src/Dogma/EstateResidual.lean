import Dogma.EstateDistribution



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.Residual
open Promise Promise.Portfolio
open Inheritance.File.Principal (Basis inherited_iff heirDebt unpaid)

def prior (a : Moment) (ps : List (Item Delivery)) := ps.filter (fun p => p.time.through a)
def record (x : DebtBalance) (a : Moment) (f : File) (ps : List (Item Delivery)) :=
  {Heirs.account x f with receipts:=prior a ps}
def came (x : DebtBalance) (r : Row) :=
  {x.principal with debtor:=r.grant.heir,units:=x.due}

def table (c : Cover) (x : DebtBalance) (a : Moment) (f : File) (ps : List (Item Delivery)) :=
  f.complete==.yes && decide (f.rows≠[]) &&
  EventKeys.distinct (f.rows.map (fun r => r.grant.heir)) && EventKeys.distinct (keys f.rows) &&
  total (f.rows.map (fun r => r.grant.value))==f.verifiedTotal &&
  x.file.born.earlier f.event.happened && c.signed.earlier f.event.happened &&
  x.principal==x.file.debt && x.component==.principal &&
  (prior a ps).all (fun p => x.file.born.through p.time) &&
  Mortal.outcome (record x a f ps) a true==some (.estate,x.due)

def row (c : Cover) (x : DebtBalance) (a : Moment) (f : File) (ps : List (Item Delivery)) (r : Row) :=
  r.grant.heir != c.guaranty.surety &&
  total (r.assets.map Asset.value)==r.grant.value &&
  Mortal.enforce (record x a f ps) r.grant a a true false false==
    some (came x r,.separate,min x.due (usable r))

def listed (c : Cover) (x : DebtBalance) (a : Moment) (f : File) (ps : List (Item Delivery)) :=
  table c x a f ps && c.guaranty.id != x.principal.key && f.rows.all (row c x a f ps)

def openCase (c : Cover) (x : DebtBalance) (a : Moment) (f : File) (ps : List (Item Delivery)) :=
  if listed c x a f ps then recover c x a else none

theorem demand (c x a f ps r) :
    openCase c x a f ps=some r ↔ listed c x a f ps=true ∧
    Within c x a ∧ 0<amount (prepare c x a) x.due ∧
    r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,x.file.debt.key,
       .money x.currency,amount (prepare c x a) x.due⟩ := by
  cases h : listed c x a f ps <;> simp [openCase,h,recover_iff]

theorem each (c x a f ps) (h : listed c x a f ps=true) :
    EventKeys.Unique (f.rows.map (fun r => r.grant.heir)) ∧ EventKeys.Unique (keys f.rows) ∧
    ∀ r ∈ f.rows, Inheritance.File.Principal.Basis (record x a f ps) r.grant a a ∧
      Mortal.acquire (record x a f ps) r.grant a a true=some (came x r) ∧
      Mortal.enforce (record x a f ps) r.grant a a true false false=
        some (came x r,.separate,min x.due (usable r)) ∧
      r.grant.heir≠c.guaranty.surety ∧ r.grant.heir≠x.principal.creditor := by
  simp only [listed,table,Bool.and_eq_true,EventKeys.distinct_iff,List.all_eq_true,and_assoc] at h
  obtain ⟨_,_,d,g,_,_,_,_,_,_,_,_,allRows⟩ := h
  refine ⟨d,g,?_⟩
  intro r m
  have k := allRows r m
  simp only [row,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at k
  obtain ⟨acc,apart,_⟩ := (Mortal.recovery ..).mp k.2
  exact ⟨((inherited_iff (record x a f ps) r.grant a a (came x r)).mp ⟨rfl,acc⟩).1,acc,k.2,k.1.1,apart⟩

theorem paid (c x a f ps) (h : listed c x a f ps=true) :
    Trace.Admissible (prior a ps) ∧
    (∀ p∈prior a ps, Qualifies x.principal p ∧ x.file.born.through p.time=true ∧
      p.time.earlier f.event.happened=true) ∧
    ∃ n, Received x.principal a (prior a ps) n ∧ n+x.due=x.principal.units ∧ 0<x.due := by
  have one := (each _ _ _ _ _ h).2.2
  simp only [listed,table,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,and_assoc] at h
  obtain ⟨_,ne,_,_,_,_,_,_,_,born,occ,_,_⟩ := h
  obtain ⟨info,who,when,_,_,_,n,u,l⟩ := (Mortal.transmitted ..).mp occ
  have live : Mortal.affected (record x a f ps).debt .debtor f.event a true=true := by
    change x.principal.debtor=f.event.who at who
    change f.event.happened.through a=true at when
    simp [Mortal.affected,Mortal.party,record,Heirs.account,who,when]
  refine ⟨info.2.1,?_,n,u,?_⟩
  · intro p hp
    obtain ⟨j,_,k⟩ := info.2.2 p hp
    exact ⟨j,born _ hp,k live⟩
  have ex : ∃ r, r∈f.rows := by
    cases k : f.rows with
    | nil => exact False.elim (ne k)
    | cons r rs => exact ⟨r,by simp⟩
  obtain ⟨r,m⟩ := ex
  have pos := (one r m).1.2.2.2.2.2.2.2
  unfold unpaid at pos
  rw [(received_iff ..).mpr u] at pos
  change x.principal.units-n=x.due at l
  change 0<x.principal.units-n at pos
  omega

theorem same (c x a f g ps) (u : listed c x a f ps=true) (v : listed c x a g ps=true) :
    openCase c x a f ps=openCase c x a g ps := by simp [openCase,u,v]

end Dogma.Personal.Transfer.Heirs.Residual
