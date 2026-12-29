import Dogma.WaitForGrant
import Dogma.BeforePayment




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait
open Company Redress.Delay

inductive Basis where | document | statute
  deriving DecidableEq, Repr




structure File where
  g : Grant
  p : Presentation
  personalSigned : Bool
  basis : Basis
  laws : List Recipient.Mandate
  notices : List Notice
  calendar : Calendar
  deriving Repr, DecidableEq

inductive Requirement where | statute | further | manager | personal
  deriving DecidableEq, Repr


def requirement (f : File) : Requirement :=
  if f.basis == .statute then .statute
  else if f.g.specialForm then .further
  else if f.g.firm then .manager else .personal

theorem requirement_iff (f : File) (r : Requirement) :
    requirement f = r ↔
      (f.basis = .statute ∧ r = .statute) ∨
      (f.basis = .document ∧
        ((f.g.specialForm = true ∧ r = .further) ∨
          (f.g.specialForm = false ∧
            ((f.g.firm = true ∧ r = .manager) ∨ (f.g.firm = false ∧ r = .personal))))) := by
  cases h : f.basis <;> cases s : f.g.specialForm <;> cases u : f.g.firm <;>
    simp [requirement,h,s,u] <;> exact eq_comm

def parties (b : Bond) (who : Person) :=
  b.debtor != b.creditor && who != b.creditor && who != b.debtor

def Parties (b : Bond) (who : Person) :=
  b.debtor ≠ b.creditor ∧ who ≠ b.creditor ∧ who ≠ b.debtor

theorem parties_iff (b who) : parties b who = true ↔ Parties b who := by
  simp [parties,Parties,and_assoc]

def mark (f : File) :=
  if f.g.firm then f.p.managerSigned
  else f.personalSigned && f.g.signatory == f.g.creditor

def Signed (f : File) :=
  (f.g.firm = true ∧ f.p.managerSigned = true) ∨
  (f.g.firm = false ∧ f.personalSigned = true ∧ f.g.signatory = f.g.creditor)

theorem mark_iff (f) : mark f = true ↔ Signed f := by
  cases h : f.g.firm <;> simp [mark,Signed,h]


def plain (f : File) :=
  parties f.p.bond f.p.named && f.g.forReceipt && f.g.debt == f.p.bond &&
    f.g.creditor == f.p.bond.creditor && f.g.representative == f.p.named &&
    f.g.signed.through f.p.time && !f.g.specialForm && f.p.form == .simple && mark f

def Plain (f : File) :=
  Parties f.p.bond f.p.named ∧ f.g.forReceipt = true ∧ f.g.debt = f.p.bond ∧
  f.g.creditor = f.p.bond.creditor ∧ f.g.representative = f.p.named ∧
  f.g.signed.through f.p.time = true ∧ f.g.specialForm = false ∧
  f.p.form = .simple ∧ Signed f

theorem plain_iff (f) : plain f = true ↔ Plain f := by
  simp [plain,Plain,parties_iff,mark_iff,and_assoc]

theorem companyPlain (f : File) (org : f.g.firm = true) :
    plain f = (ordinary f.g f.p && f.p.managerSigned) := by
  apply Bool.eq_iff_iff.mpr
  simp [plain_iff,Plain,Signed,Parties,ordinary_iff,Scope,org,and_assoc,and_left_comm,and_comm]




def byLaw (f : File) (t : Moment) :=
  parties f.p.bond f.p.person && f.p.identified && f.laws.any fun m =>
    m.who == f.p.person && m.byWhom == f.p.bond.creditor &&
    m.which == f.p.bond.key && m.deal == f.p.bond.deal && m.capacity.onDate t == .valid

def Statutory (f : File) (t : Moment) :=
  Parties f.p.bond f.p.person ∧ f.p.identified = true ∧
  ∃ m ∈ f.laws, m.who = f.p.person ∧ m.byWhom = f.p.bond.creditor ∧
    m.which = f.p.bond.key ∧ m.deal = f.p.bond.deal ∧ m.capacity.onDate t = .valid

theorem law_iff (f t) : byLaw f t = true ↔ Statutory f t := by
  simp [byLaw,Statutory,parties_iff,List.any_eq_true,and_assoc]

def InTerm (g : Grant) (t : Moment) :=
  ∀ u, g.expires = some u → t.earlier u = true

theorem term_iff (g : Grant) (t : Moment) : g.expires.all t.earlier = true ↔ InTerm g t := by
  cases h : g.expires <;> simp [InTerm,h]



def inForce (f : File) (t : Moment) (sig : Bool) :=
  plain f && sig && (!f.g.firm || f.g.posts.any (director f.g)) &&
    f.p.time.through t && f.g.expires.all t.earlier

def Issued (f : File) (t : Moment) (sig : Bool) :=
  Plain f ∧ sig = true ∧ (f.g.firm = true → Competent f.g) ∧
    f.p.time.through t = true ∧ InTerm f.g t

theorem force_iff (f t sig) : inForce f t sig = true ↔ Issued f t sig := by
  simp only [inForce,Issued,Bool.and_eq_true,Bool.or_eq_true,plain_iff,director_iff,term_iff,and_assoc]
  cases f.g.firm <;> simp

theorem companyForce (f : File) (org : f.g.firm = true) (t sig) :
    inForce f t sig = active f.g f.p t sig := by
  simp [inForce,companyPlain f org,active,issued,org]




def byDocument (f : File) (t : Moment) : Evidence :=
  Evidence.conclude f.p.authenticSignature.options
    (fun sig => personKnown f.p && inForce f t sig)

theorem document_iff (f t b) : (byDocument f t).allows b = true ↔
    ∃ sig, f.p.authenticSignature.allows sig = true ∧
      (b = true ↔ f.p.identified = true ∧ f.p.person = f.p.named ∧ Issued f t sig) := by
  simp only [byDocument,Evidence.conclude_iff,Evidence.option_iff]
  simp only [←force_iff,←and_assoc,←known_iff,←Bool.and_eq_true]
  have pair (u : Bool) : u = b ↔ (b = true ↔ u = true) :=
    ⟨fun h => by rw [h], fun h => (Bool.eq_iff_iff.mpr h).symm⟩
  simp only [pair]

theorem expired (f : File) (t u : Moment) (endAt : f.g.expires = some u)
    (past : u.through t = true) : (byDocument f t).allows true = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨sig,_,k⟩ := (document_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,term⟩ := k.mp rfl
  have e := term u endAt
  simp only [Moment.through_iff,Moment.before_iff] at past e
  omega

end Dogma.Verification.CitizenWait
