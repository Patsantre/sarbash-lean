import Dogma.ForeignTender


set_option autoImplicit false
namespace Dogma.Foreign.PersonalOffer
open Actor

def scope (v : Reading) (t : Tender) :=
  t.frame.principal.debtor != t.frame.principal.creditor && t.frame.intact &&
  t.frame.remote && t.frame.same && !t.elsewhereDefective &&
  (inFull t || (Instalments.inside (parts t) t.frame.asDebtor &&
      (Instalments.permits (parts t) t.frame.asDebtor || !t.selectPerson.isEmpty))) &&
  (!(grounds v t).isEmpty || !t.selectPerson.isEmpty)

def Established (v : Reading) (t : Tender) :=
  t.frame.principal.debtor ≠ t.frame.principal.creditor ∧ t.frame.intact=true ∧
  Outsider t.frame ∧ Same t.frame ∧ t.elsewhereDefective=false ∧
  (t.frame.proposal.what.units=t.frame.principal.units ∨
    Instalments.Divisible (parts t) t.frame.asDebtor ∧
      ((∃ p∈t.partRules,Instalments.Matches t.frame.asDebtor p) ∨ ∃ s,s∈t.selectPerson)) ∧
  ((∃ a,Cause v t a) ∨ ∃ s,s∈t.selectPerson)

theorem scope_iff (v t) : scope v t=true ↔ Established v t := by
  have g : (grounds v t).isEmpty=false ↔ ∃ a,Cause v t a := by
    simp only [← grounds_iff]
    cases grounds v t <;> simp [List.isEmpty,exists_or]
  have selected : t.selectPerson.isEmpty=false ↔ ∃ s,s∈t.selectPerson := by
    cases t.selectPerson <;> simp [List.isEmpty,exists_or]
  simp only [scope,Established,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
    remote_iff,same_iff,inFull,beq_iff_eq,g,selected,Bool.or_eq_true,
    Instalments.inside_iff,Instalments.permission_iff]
  simp [parts,and_assoc]

inductive Choice where | decline | accept
  deriving Repr, DecidableEq
def options (v : Reading) (t : Tender) : List Choice :=
  if scope v t then if t.selectPerson.isEmpty then [.accept] else [.accept,.decline]
  else []

theorem accept (v t) : Choice.accept∈options v t ↔ Established v t := by
  unfold options
  rw [←scope_iff]
  cases scope v t <;> cases t.selectPerson.isEmpty <;> decide

theorem decline (v t) : Choice.decline∈options v t ↔
    Established v t ∧ ∃ s,s∈t.selectPerson := by
  rw [←scope_iff]
  unfold options
  cases scope v t <;> cases t.selectPerson <;> simp [List.isEmpty,exists_or]

theorem only (v t) (h : Established v t) :
    must v t=true ↔ t.selectPerson=[] := by
  obtain ⟨_,_,x,u,d,f,k⟩ := h
  rw [required_iff]
  refine ⟨fun z => z.1.2.2.2.1,fun a => ⟨⟨x,u,d,a,?_⟩,?_⟩⟩
  · simpa [a] using f
  · simpa [a] using k

theorem personalOptions (v t) (s) (p : s∈t.selectPerson) :
    options v t=[.accept,.decline] ↔
      t.frame.principal.debtor ≠ t.frame.principal.creditor ∧ t.frame.intact=true ∧
      Outsider t.frame ∧ Same t.frame ∧ t.elsewhereDefective=false ∧
      (t.frame.proposal.what.units=t.frame.principal.units ∨
        Instalments.Divisible (parts t) t.frame.asDebtor) := by
  have h : t.selectPerson.isEmpty=false := by cases e : t.selectPerson <;> simp_all [List.isEmpty]
  have a : ∃ w,w∈t.selectPerson := ⟨s,p⟩
  by_cases e : t.frame.proposal.what.units=t.frame.principal.units <;>
    simp [options,h,scope_iff,Established,a,e]


def exposed (v : Reading) (t : Tender) : List Person :=
  if Choice.decline∈options v t then
    if t.frame.assigned then [t.frame.principal.debtor,t.frame.proposal.what.giver]
    else [t.frame.proposal.what.giver]
  else []

theorem both (v t) (h : Established v t) (q : Commissioned t.frame)
    (s) (p : s∈t.selectPerson) :
    t.frame.principal.debtor≠t.frame.proposal.what.giver ∧
    exposed v t=[t.frame.principal.debtor,t.frame.proposal.what.giver] ∧
    must v t=false ∧ Choice.accept∈options v t ∧ Choice.decline∈options v t := by
  have w := (decline ..).mpr ⟨h,s,p⟩
  exact ⟨Ne.symm h.2.2.1.1,by simp [exposed,w,assigned_iff,q],personal v t s p,
    (accept ..).mpr h,w⟩

structure Response where
  byWhom : Person
  toWhom : Person
  debt : Bond
  offer : Key
  act : Choice
  deriving DecidableEq, Repr
def related (t : Tender) (r : Item Response) :=
  let x := t.frame.proposal
  r.uid != x.uid && r.deal==t.frame.principal.deal &&
    r.what.byWhom==t.frame.principal.creditor && r.what.toWhom==x.what.giver &&
    r.what.debt==t.frame.principal && r.what.offer==x.uid && x.time.earlier r.time &&
    (opened t.frame).all (fun a => a.uid != r.uid)

def given (t : Tender) (d : Moment) (xs : List (Item Response)) :=
  (xs.filter (fun x => x.time.through d)).filter (related t)

theorem directed (t d xs r) : r∈given t d xs ↔
    r∈xs ∧ r.time.through d=true ∧ r.uid≠t.frame.proposal.uid ∧
    r.deal=t.frame.principal.deal ∧ r.what.byWhom=t.frame.principal.creditor ∧
    r.what.toWhom=t.frame.proposal.what.giver ∧ r.what.debt=t.frame.principal ∧
    r.what.offer=t.frame.proposal.uid ∧ t.frame.proposal.time.earlier r.time=true ∧
    ∀ a∈opened t.frame,a.uid≠r.uid := by
  simp [given,List.mem_filter,related,List.all_eq_true,and_assoc]
end Dogma.Foreign.PersonalOffer
