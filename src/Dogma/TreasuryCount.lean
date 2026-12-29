import Dogma.TreasuryPaths

set_option autoImplicit false
namespace Dogma.Edict.Treasury.Public
open Record.Index (Register Expense find)

def Case.row (a : Case) : Expense := ⟨a.g,a.kind,a.loss,a.victim,a.defendant⟩

def placed (r : Register) (a : Case) :=
  r.complete==.yes && a.loss.deal==a.g.target.deal &&
    find r a.loss.deal a.loss.id == [a.row]

theorem relates (r a) : placed r (fromClaim a) = Record.Index.fixed r a := rfl

def matchesCase (a : Case) (t : Moment) :=
  publication a.g t && a.g.target==a.contract && party a.g a.victim &&
    a.g.fromWho.treasury==a.defendant && a.defendant !=a.g.fromWho.organ &&
    a.victim !=a.defendant && a.kind !=.priceReceived &&
    a.g.id !=a.contract.key && a.loss.id !=a.contract.key

def Parties (a : Case) (t : Moment) :=
  valid a.g=true ∧ a.g.issued.through t=true ∧ a.g.target=a.contract ∧
  (a.victim=a.g.target.debtor ∨ a.victim=a.g.target.creditor) ∧
  a.g.fromWho.treasury=a.defendant ∧ a.defendant≠a.g.fromWho.organ ∧
  a.victim≠a.defendant ∧ a.kind≠.priceReceived ∧
  a.g.id≠a.contract.key ∧ a.loss.id≠a.contract.key

theorem names (a t) : matchesCase a t=true ↔ Parties a t := by
  simp [matchesCase,Parties,publication,party,and_assoc]

def right (r : Register) (a : Case) (t : Moment) (k : Path) (conditions : Bool) :=
  Redress.consequence a.incident t a.loss
    (placed r a && matchesCase a t && path a t k && conditions)

def Title (r : Register) (a : Case) (t : Moment) (k : Path) (conditions : Bool) :=
  placed r a=true ∧ Parties a t ∧ Ground a t k ∧ conditions=true ∧
    Redress.Interest a.incident t a.loss ∧ a.loss.id≠a.g.id

theorem right_iff (r a t k c b) :
    right r a t k c=some b ↔ Title r a t k c ∧ Redress.newDuty a.incident a.loss=b := by
  simp only [right,Redress.cause,Bool.and_eq_true,names,path_iff,Title]
  exact ⟨fun ⟨i,⟨⟨⟨p,q⟩,y⟩,u⟩,e,h⟩ => ⟨⟨p,q,y,u,i,e⟩,h⟩,
    fun ⟨⟨p,q,y,u,i,e⟩,h⟩ => ⟨i,⟨⟨⟨p,q⟩,y⟩,u⟩,e,h⟩⟩

theorem target {r a t k c b} (h : right r a t k c=some b) :
    b.debtor=a.defendant ∧ b.debtor≠a.g.fromWho.organ ∧ b.creditor=a.victim ∧
    b.source=a.g.id ∧ b.key=a.loss.id ∧ b.units=a.loss.units := by
  obtain ⟨⟨_,⟨_,_,_,_,d,no,_⟩,_⟩,rfl⟩ := (right_iff ..).mp h
  exact ⟨d,fun e => no (d.symm.trans e),rfl,rfl,rfl,rfl⟩

def ledger (r : Register) (a : Case) (t : Moment) :=
  Trace.snapshot r.money a.contract.deal t

def cash (r : Register) (a : Case) (t : Moment) :=
  let es := ledger r a t
  if Trace.ordered es && EventKeys.disjoint (a.rows t) es then
    some (volume (Redress.newDuty a.incident a.loss) t
      (es.filter fun e => a.loss.atTime.through e.time))
  else none

theorem former (r : Register) (a t) :
    cash r (fromClaim a) t = Record.cash a t r.money := rfl

def balance (r : Register) (a : Case) (t : Moment) (k : Path) (c : Bool) :=
  let es := ledger r a t
  if EventKeys.disjoint (a.rows t) es then
    Redress.demand a.incident t a.loss (placed r a && matchesCase a t && path a t k && c) es
  else none

theorem balance_iff (r a t k c n) :
    balance r a t k c=some n ↔
    Title r a t k c ∧ Trace.Admissible (ledger r a t) ∧
    (∀ x ∈ a.rows t, ∀ y ∈ ledger r a t, x.uid≠y.uid) ∧
    ∃ j, Received (Redress.newDuty a.incident a.loss) t
      ((ledger r a t).filter fun e => a.loss.atTime.through e.time) j ∧
      a.loss.units-j=n := by
  simp only [balance,← EventKeys.disjoint_iff]
  by_cases h : EventKeys.disjoint (a.rows t) (ledger r a t)=true
  · rw [if_pos h,Redress.demand_iff]
    constructor
    · rintro ⟨b,e,u,x⟩
      obtain ⟨p,rfl⟩ := (right_iff ..).mp e
      exact ⟨p,u,h,x⟩
    · rintro ⟨p,u,_,x⟩
      exact ⟨_,(right_iff ..).mpr ⟨p,rfl⟩,u,x⟩
  · simp [h]

theorem remainder (r a t k c n) :
    balance r a t k c=some n ↔
      Title r a t k c ∧ ∃ j, cash r a t=some j ∧ a.loss.units-j=n := by
  simp only [balance_iff,cash,← EventKeys.disjoint_iff,←Trace.ordered_iff,←received_iff]
  by_cases q : Trace.ordered (ledger r a t)=true <;>
    by_cases h : EventKeys.disjoint (a.rows t) (ledger r a t)=true <;> simp [q,h]

def paths (r : Register) (a : Case) (t : Moment) (k : Path) (e : Evidence) :=
  e.options.map fun b => (b,balance r a t k b)

theorem paths_iff (r a t k e c n) : (c,some n) ∈ paths r a t k e ↔
    e.allows c=true ∧ Title r a t k c ∧ ∃ j, cash r a t=some j ∧ a.loss.units-j=n := by
  simp [paths,Evidence.option_iff,remainder]
  constructor
  · rintro ⟨_,b,rfl,p,z⟩; exact ⟨b,p,z⟩
  · exact fun ⟨b,p,z⟩ => ⟨_,b,rfl,p,z⟩

end Dogma.Edict.Treasury.Public
