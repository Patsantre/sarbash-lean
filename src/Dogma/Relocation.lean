import Dogma.PlaceRules



set_option autoImplicit false
namespace Dogma.Venue

structure Move where
  before : Case
  following : Case
  oldSite : Nat
  newSite : Nat
  date : Moment
  movedBy : Person
  notified : Option Moment
  deriving Repr, DecidableEq

def changed (v : Voice) (m : Move) (cut : Moment) :=
  m.before.claim == m.following.claim && m.before.born == m.following.born &&
  m.before.creditorHomeAtBirth == m.following.creditorHomeAtBirth &&
  m.before.born.earlier m.date && m.date.through cut && m.oldSite != m.newSite &&
  decide (m.oldSite ∈ answers v .all false m.before) &&
  decide (m.newSite ∈ answers v .all false m.following) &&
  decide (m.oldSite ∉ answers v .all false m.following)

def Moved (v : Voice) (m : Move) (cut : Moment) :=
  m.before.claim = m.following.claim ∧ m.before.born = m.following.born ∧
  m.before.creditorHomeAtBirth = m.following.creditorHomeAtBirth ∧
  m.before.born.earlier m.date = true ∧ m.date.through cut = true ∧ m.oldSite ≠ m.newSite ∧
  Legal v .all false m.before m.oldSite ∧ Legal v .all false m.following m.newSite ∧
  ¬ Legal v .all false m.following m.oldSite

theorem changed_iff (v : Voice) (m : Move) (cut : Moment) :
    changed v m cut = true ↔ Moved v m cut := by
  simp [changed,Moved,answers_iff,and_assoc]

def pair (b : Bond) (a c : Person) :=
  a != c && ((a == b.creditor && c == b.debtor) || (a == b.debtor && c == b.creditor))

def Parties (b : Bond) (a c : Person) :=
  a ≠ c ∧ ((a = b.creditor ∧ c = b.debtor) ∨ (a = b.debtor ∧ c = b.creditor))

theorem pair_iff (b : Bond) (a c : Person) : pair b a c = true ↔ Parties b a c := by
  simp [pair,Parties]

structure Extra where
  paidBy : Person
  baseCost : Nat
  totalCost : Nat
  dueToChange : Bool
  danger : Option Key
  addedRisk : Bool
  deriving Repr, DecidableEq

def cost (v : Voice) (m : Move) (cut : Moment) (e : Extra) :=
  if changed v m cut && pair m.before.claim m.movedBy e.paidBy &&
      e.dueToChange && decide (e.baseCost < e.totalCost) then
    some (m.movedBy,e.paidBy,e.totalCost-e.baseCost) else none

theorem cost_iff (v : Voice) (m : Move) (cut : Moment) (e : Extra) (a b : Person) (n : Nat) :
    cost v m cut e = some (a,b,n) ↔
      Moved v m cut ∧ Parties m.before.claim m.movedBy e.paidBy ∧
      e.dueToChange = true ∧ 0 < n ∧ e.baseCost+n = e.totalCost ∧ m.movedBy = a ∧ e.paidBy = b := by
  simp only [cost,Bool.and_eq_true,changed_iff,pair_iff,decide_eq_true_eq]
  split
  · next h =>
    simp only [Bool.and_eq_true,changed_iff,pair_iff,decide_eq_true_eq] at h
    simp [h.1.1.1,h.1.1.2,h.1.2]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨by omega,by omega,a,b⟩
    · rintro ⟨_,j,a,b⟩
      exact ⟨a,b,by omega⟩
  · next h =>
    simp only [Bool.and_eq_true,changed_iff,pair_iff,decide_eq_true_eq] at h
    constructor
    · intro t; cases t
    rintro ⟨a,b,c,i,j,_⟩
    exact h ⟨⟨⟨a,b⟩,c⟩,by omega⟩

def risk (v : Voice) (m : Move) (cut : Moment) (e : Extra) :=
  if changed v m cut && pair m.before.claim m.movedBy e.paidBy && e.addedRisk then
    e.danger.map (fun r => (m.movedBy,r)) else none

theorem risk_iff (v : Voice) (m : Move) (cut : Moment) (e : Extra) (a : Person) (r : Key) :
    risk v m cut e = some (a,r) ↔
      Moved v m cut ∧ Parties m.before.claim m.movedBy e.paidBy ∧
      e.addedRisk = true ∧ e.danger = some r ∧ m.movedBy = a := by
  simp only [risk,Bool.and_eq_true,changed_iff,pair_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true,changed_iff,pair_iff,decide_eq_true_eq] at h
    cases e.danger <;> simp [h.1.1,h.1.2,h.2,and_comm]
  · next h =>
    simp only [Bool.and_eq_true,changed_iff,pair_iff,decide_eq_true_eq] at h
    exact ⟨(fun e => by cases e),fun ⟨a,b,c,_⟩ => False.elim (h ⟨⟨a,b⟩,c⟩)⟩

theorem knowledge (v : Voice) (m : Move) (t : Moment) (e : Extra) (q : Option Moment) :
    cost v {m with notified:=q} t e = cost v m t e ∧
    risk v {m with notified:=q} t e = risk v m t e := by exact ⟨rfl,rfl⟩

def freight : Move := ⟨delivered,plain (.thing 7) (.goods (.deliver 9)),7,9,⟨8,1⟩,20,none⟩
def transport : Move := ⟨misc,{misc with debtorHome:=.individual 31},11,31,⟨8,1⟩,10,none⟩
def extra (who : Person) (add : Nat) : Extra := ⟨who,18,18+add,true,some 77,true⟩

def oldControl (day who msg : Nat) :=
  let m := if who == 10 then transport else
    Move.mk (plain (.thing 7) (.goods (.deliver 11))) (plain (.thing 7) (.goods (.deliver 31)))
      11 31 ⟨8,1⟩ 20 none
  let y := {m with notified:=some ⟨msg,1⟩}
  let e := extra (if who == 10 then 20 else 10) 9
  (((cost .quote y ⟨day,9⟩ e).map Prod.fst).getD 0,((risk .quote y ⟨day,9⟩ e).map Prod.fst).getD 0)

theorem remains (v : Voice) (m : Move) (t : Moment) (e : Extra)
    (stay : Legal v .all false m.following m.oldSite) :
    changed v m t=false ∧ cost v m t e=none ∧ risk v m t e=none := by
  have stop : changed v m t=false := by
    rw [← Bool.not_eq_true,changed_iff]
    intro h
    exact h.2.2.2.2.2.2.2.2 stay
  simp [cost,risk,stop]

def twoStores := goods true [store 2,{store 1 with place:=33,kind:=.production}] false
def detour : Move := ⟨twoStores,twoStores,31,33,⟨8,1⟩,20,none⟩

theorem withoutChange :
    answers .quote .all false twoStores=[31,33] ∧
    changed .quote detour ⟨9,1⟩=false ∧ cost .quote detour ⟨9,1⟩ (extra 10 10)=none := by
  decide

theorem examples :
    cost .quote freight ⟨8,0⟩ (extra 10 10) = none ∧
    cost .quote freight ⟨8,1⟩ (extra 10 10) = some (20,10,10) ∧
    cost .quote {freight with notified:=some ⟨7,1⟩} ⟨8,1⟩ (extra 10 10) = some (20,10,10) ∧
    cost .quote freight ⟨8,1⟩ (extra 20 10) = none ∧
    cost .quote freight ⟨8,1⟩ {extra 10 10 with dueToChange:=false} = none ∧
    risk .quote freight ⟨8,1⟩ {extra 10 10 with dueToChange:=false} = some (20,77) ∧
    risk .quote freight ⟨8,1⟩ {extra 10 10 with addedRisk:=false} = none ∧
    cost .quote transport ⟨9,1⟩ (extra 20 10) = some (10,20,10) ∧
    cost .quote transport ⟨9,1⟩ (extra 20 0) = none ∧
    changed .quote ⟨pay,pay,21,22,⟨8,1⟩,20,none⟩ ⟨9,1⟩ = false ∧
    changed .quote ⟨pay,setAddress pay 22,21,22,⟨8,1⟩,20,none⟩ ⟨9,1⟩ = true ∧
    oldControl 7 20 9 = (0,0) ∧ oldControl 8 10 9 = (10,10) := by decide

end Dogma.Venue
