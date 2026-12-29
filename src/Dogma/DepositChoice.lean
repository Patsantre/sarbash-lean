import Dogma.DisciplineSample



set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline
open PublicationFile (Residence Papers)
inductive Place where | borrower | lender deriving DecidableEq, Repr
structure Survey where
  residence : Residence
  averages : List Publication
  accepted : Evidence
  deriving DecidableEq, Repr

def person (b : Bond) : Place → Person
  | .borrower => b.debtor
  | .lender => b.creditor

def location (b : Bond) (who : Place) (t : Moment) (a : Survey) (d : Nat) :=
  a.residence.holder.creditor==person b who && a.residence.known.through t &&
    decide (a.residence.first≤d ∧ d≤a.residence.last) &&
    a.residence.accepted==.yes && a.accepted==.yes

def Located (b : Bond) (who : Place) (t : Moment) (a : Survey) (d : Nat) :=
  a.residence.holder.creditor=person b who ∧ a.residence.known.through t=true ∧
    a.residence.first≤d ∧ d≤a.residence.last ∧ a.residence.accepted=.yes ∧ a.accepted=.yes

def sample (b : Bond) (t : Moment) (a : Survey) (d : Nat) :=
  (a.averages.filter fun q => b.object==.money q.currency &&
    q.market==a.residence.holder.home.address && q.product==.retailDeposit &&
    decide (q.lo≤d ∧ d≤q.hi ∧ q.known≤t.day ∧ d≤t.day)).map Publication.rate

def Average (b : Bond) (t : Moment) (a : Survey) (d n : Nat) :=
  ∃ q ∈ a.averages, b.object=.money q.currency ∧ q.market=a.residence.holder.home.address ∧
    q.product=.retailDeposit ∧ q.lo≤d ∧ d≤q.hi ∧ q.known≤t.day ∧ d≤t.day ∧ q.rate=n

theorem local_iff (b t a d n) : n ∈ sample b t a d ↔ Average b t a d n := by
  simp [sample,Average,List.mem_filter,List.mem_map,and_assoc]

def saving (b : Bond) (who : Place) (t : Moment) (a : Survey) (d : Nat) :=
  if location b who t a d then Injury.Replace.unique (sample b t a d) else none

theorem saving_iff (b who t a d n) : saving b who t a d=some n ↔
    Located b who t a d ∧ Average b t a d n ∧ ∀ k, Average b t a d k → k=n := by
  simp [saving,Defects.if_result,Injury.Replace.price_iff,location,Located,local_iff,and_assoc]

theorem named (b t a d n k)
    (old : saving b .borrower t a d=some n)
    (new : saving b .lender t a d=some k) (dis : b.debtor≠b.creditor) : False := by
  have left := ((saving_iff ..).mp old).1.1
  have right := ((saving_iff ..).mp new).1.1
  exact dis (left.symm.trans right)



def similar (f : Papers) : Survey := ⟨f.place,f.rates.table,.yes⟩

theorem sameSource (b t) (f : Papers) (d n) (j : f.place.holder=f.rates.forum)
    (official : ∀ q ∈ f.rates.table, q.issuer=true)
    (s : f.rates.special=none) :
    saving b .lender t (similar f) d=some n ↔ PublicationFile.rate b t f d=some n := by
  have h : PublicationFile.route b t.day d f.rates.special=.normal := by rw [s]; rfl
  rw [saving_iff,PublicationFile.ordinary _ _ _ _ _ h]
  by_cases a : f.place.holder.creditor=b.creditor
  · have eq (k) : Average b t (similar f) d k ↔ PublicationFile.Statement b t f d k := by
      have holder : b.creditor=f.rates.forum.creditor := by rw [← j,a]
      constructor
      · rintro ⟨q,m,obj,place,y⟩
        change q.market=f.place.holder.home.address at place
        rw [j] at place
        exact ⟨q,m,holder,obj,place,official q m,y⟩
      rintro ⟨q,m,_,obj,place,_,y⟩
      rw [← j] at place
      exact ⟨q,m,obj,place,y⟩
    simp only [Located,person,eq]
    simp only [similar,j,a,true_and,and_true]
    simp [and_assoc,and_left_comm,and_comm]
  · simp only [Located,person,similar]
    simp [a]

end Dogma.Overdue.Period.Discipline
