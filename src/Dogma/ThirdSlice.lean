import Dogma.ThirdLodging
import Dogma.TenderDeposit

set_option autoImplicit false
namespace Dogma.Deposit.Third.Slice
open Foreign (Tender)
open Actor (opened)




def joint (f : File) (t : Tender) :=
  f.debt==t.frame.principal && f.date==t.frame.proposal.time &&
    f.office.who != t.frame.proposal.what.giver && t.frame.intact

def terms (t : Tender) :=
  Foreign.inFull t ||
    Instalments.decidePart .ordinary (Foreign.parts t) t.frame.asDebtor == .mustAccept

def debtor (f : File) (t : Tender) :=
  t.frame.same && terms t && f.office.kind==.notary && byLaw f

def enter (v : Foreign.Reading) (f : File) (t : Tender) :=
  joint f t && Foreign.must v t && f.office.kind==.notary && byLaw f

def Eligible (v : Foreign.Reading) (f : File) (t : Tender) :=
  f.debt=t.frame.principal ∧ f.date=t.frame.proposal.time ∧
  f.office.who≠t.frame.proposal.what.giver ∧ t.frame.intact=true ∧
  Foreign.Proper t ∧ (∃ a, Foreign.Cause v t a) ∧ f.office.kind=.notary ∧ Statutory f

theorem enter_iff (v f t) : enter v f t=true ↔ Eligible v f t := by
  simp [enter,joint,Eligible,Foreign.required_iff,byLaw_iff,and_assoc]

theorem debtor_iff (f t) : debtor f t=true ↔
    Actor.Same t.frame ∧
    (t.frame.proposal.what.units=t.frame.principal.units ∨
      Instalments.Divisible (Foreign.parts t) t.frame.asDebtor ∧
        ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p) ∧
    f.office.kind=.notary ∧ Statutory f := by
  simp [debtor,Actor.same_iff,terms,Foreign.inFull,Instalments.required_iff,Foreign.parts,
    byLaw_iff,and_assoc]

theorem sameAccess (v f t) (l : joint f t=true) (m : Foreign.must v t=true) :
    enter v f t=debtor f t := by
  have proper := ((Foreign.required_iff ..).mp m).1
  rw [Bool.eq_iff_iff,debtor_iff]
  simp [enter,l,m,byLaw_iff,proper.2.1,proper.2.2.2.2]

theorem old (v f t) :
    right v f t=true ↔ enter v f t=true ∧ t.frame.proposal.what.units=t.frame.principal.units := by
  simp only [right,enter,same,joint,Foreign.inFull,Bool.and_eq_true,beq_iff_eq]
  simp [and_assoc,and_comm,and_left_comm]

theorem range {v f t} (h : enter v f t=true) :
    0<t.frame.proposal.what.units ∧ t.frame.proposal.what.units≤f.debt.units := by
  obtain ⟨eq,_,_,_,p,_⟩ := (enter_iff ..).mp h
  rw [eq]
  exact ⟨p.2.1.1.2.2.2,p.2.1.2⟩

theorem piece {v f t} (h : enter v f t=true)
    (small : t.frame.proposal.what.units<f.debt.units) :
    right v f t=false ∧ t.divisible=true ∧ t.allTogether=false ∧
      ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p := by
  obtain ⟨eq,_,_,_,p,_⟩ := (enter_iff ..).mp h
  rw [eq] at small
  have q := p.2.2.2.2.resolve_left (Nat.ne_of_lt small)
  rw [← Bool.not_eq_true,old]
  exact ⟨(fun a => (Nat.ne_of_lt small) a.2),q.1.2.2.1,q.1.2.2.2,q.2⟩

def combine (ks : List Kind) : List Foreign.Reason → List (Foreign.Reason × Kind)
  | [] => []
  | a::xs => ks.map (fun k => (a,k)) ++ combine ks xs

theorem combine_iff (ks xs c k) :
    (c,k) ∈ combine ks xs ↔ c ∈ xs ∧ k ∈ ks := by
  induction xs with
  | nil => simp [combine]
  | cons a xs ih =>
    have m : (c,k) ∈ ks.map (fun y => (a,y)) ↔ c=a ∧ k∈ks := by
      rw [List.mem_map]
      constructor
      · rintro ⟨x,h,j⟩; cases j; exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩; exact ⟨k,h,rfl⟩
    rw [combine,Joint.append,m,ih,List.mem_cons,or_and_right]

def reasons (v f t) :=
  if enter v f t then
    combine (grounds f.context) (Foreign.grounds v t)
  else []

theorem reason_iff (v f t c k) :
    (c,k) ∈ reasons v f t ↔
    Eligible v f t ∧ Foreign.Cause v t c ∧ Reason f.context k := by
  cases w : enter v f t <;> simp [reasons,←enter_iff,w,combine_iff,
    Foreign.grounds_iff,grounds_iff]

end Dogma.Deposit.Third.Slice
