import Dogma.CessionApprovalTrials




set_option autoImplicit false
namespace Dogma.Cession.Votes.Scope

structure Paper where
  sign : Approval
  exactAmount : Option Nat
  deriving Repr, DecidableEq

def covers (n : Nat) (p : Paper) :=
  p.exactAmount.isNone || p.exactAmount == some n

def collect (n : Nat) (ps : List Paper) := (ps.filter (covers n)).map Paper.sign

def Assent (m : Move) (n : Nat) (ps : List Paper) :=
  ∃ p ∈ ps, (p.exactAmount=none ∨ p.exactAmount=some n) ∧
    p.sign.transfer=m ∧ p.sign.voter=m.debtor ∧ p.sign.date.through m.date=true

theorem scoped_iff (m n ps) :
    yes m m.debtor m.date (collect n ps)=true ↔ Assent m n ps := by
  rw [yes_iff]
  simp only [collect,List.mem_map,List.mem_filter,covers,Bool.or_eq_true,beq_iff_eq,
    Option.isNone_iff_eq_none,Assent]
  constructor
  · rintro ⟨a,⟨p,⟨u,d⟩,rfl⟩,v⟩
    exact ⟨p,u,d,v⟩
  · rintro ⟨p,u,d,v⟩
    exact ⟨_,⟨p,⟨u,d⟩,rfl⟩,v⟩

structure File where
  essential : Bool
  statutory : Bool
  contractual : Bool
  papers : List Paper
  deriving Repr, DecidableEq

def facts (c : Bargain) (f : File) : Facts :=
  {essential:=f.essential,byLaw:=f.statutory,approvals:=collect c.quantity f.papers}
def clause (f : File) : Ban.Situation := {Trials.plain with ban:=f.contractual}
def decideCase (r m t c) (f : File) := allowed r m t c (facts c f) (clause f)

def Deal (r : Right) (m : Move) (t : Moment) (c : Bargain) :=
  m.date.through t=true ∧ Matches r m ∧ 0<r.b.units ∧ r.char=.ordinary ∧
  c.fromParty=m.old ∧ c.toParty=m.next ∧ c.willGive=true ∧ c.willTake=true ∧
  0<c.quantity ∧ c.quantity≤r.b.units ∧ (c.quantity=r.b.units ∨ Foreign.cashBond r.b=true)

def Entitled (r m t c) (f : File) :=
  Deal r m t c ∧ (Assent m c.quantity f.papers ∨
    (f.essential=false ∧ f.statutory=false ∧ f.contractual=false))

theorem resolved_iff (r m t c f) : decideCase r m t c f=true ↔ Entitled r m t c f := by
  unfold decideCase
  rw [approval_iff]
  simp only [Entitled,Deal,Permitted,facts,clause,Trials.plain,permission,voters,
    ← partial_iff,partialOK,Option.getD,← scoped_iff]
  cases h : yes m m.debtor m.date (collect c.quantity f.papers) <;>
    cases q : Foreign.cashBond r.b <;> simp [h,q,Option.getD,and_assoc,and_comm,and_left_comm]

def answers (r m t c) (files : List File) := Evidence.conclude files (decideCase r m t c)

theorem answers_iff (r m t c files y) :
    (answers r m t c files).allows y=true ↔
    ∃ f ∈ files, (y=true ↔ Entitled r m t c f) := by
  simp only [answers,Evidence.conclude_iff,←resolved_iff]
  cases y <;> simp

theorem certain_iff (r m t c files) :
    answers r m t c files=.yes ↔ (∃ f, f ∈ files) ∧ ∀ f ∈ files, Entitled r m t c f := by
  simp [answers,Evidence.certain_iff,resolved_iff]

namespace Tests
open Cession.Trials (m claim)
open Ban.Trials (cash today)
open Votes.Trials (offer)

def sign (q : Option Nat) (t := m.date) (p : Person := 2) : Paper :=
  ⟨⟨m,p,t,false⟩,q⟩
def ordinary : File := ⟨false,false,false,[]⟩
def only (ps : List Paper) : File := ⟨true,false,false,ps⟩
def answer (n : Nat) (fs : List File) := answers cash m today (offer n) fs

theorem modes :
    answer 100 [ordinary]=.yes ∧ answer 100 [only []]=.no ∧
    answer 100 [{ordinary with statutory:=true}]=.no ∧
    answer 100 [{ordinary with contractual:=true}]=.no ∧
    answer 100 [⟨true,true,true,[sign (some 100)]⟩]=.yes ∧
    answers cash m today {(offer 100) with willTake:=false} [ordinary]=.no ∧
    answers cash m today {(offer 100) with willGive:=false} [ordinary]=.no ∧
    answers (claim 100 .maintenance) m today (offer 100) [only [sign none]]=.no ∧
    answers cash {m with debtor:=4} today (offer 100) [ordinary]=.no := by decide

theorem subject :
    answer 40 [only [sign (some 40)]]=.yes ∧
    answer 39 [only [sign (some 40)]]=.no ∧
    answer 100 [only [sign (some 40)]]=.no ∧
    answer 100 [only [sign none]]=.yes ∧
    answer 100 [only [sign none ⟨5,2⟩]]=.no ∧
    answer 100 [only [sign none ⟨5,0⟩]]=.yes ∧
    answer 100 [only [sign none m.date 3]]=.no ∧
    answer 100 [only [⟨⟨{m with id:=77},2,m.date,false⟩,none⟩]]=.no := by decide

theorem wholeFiles :
    answer 100 []=.conflict ∧
    answer 100 [only [],only [sign none]]=.unknown ∧
    answer 100 [ordinary,only [sign none]]=.yes ∧
    answer 100 [ordinary,only [sign none],only []]=.unknown ∧
    answer 100 [only [],only [sign (some 40)]]=.no := by decide
end Tests
end Dogma.Cession.Votes.Scope
