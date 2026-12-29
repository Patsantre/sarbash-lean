import Dogma.CessionElectionTests
import Dogma.CessionFiction
import Dogma.ElectionClock



set_option autoImplicit false
namespace Dogma.MixedElection
open Alternative


theorem c0166_impossible (f : Transfer.File) (x y : Act)
    (hx : x ∈ f.c.acts) (hy : y ∈ f.c.acts) (diff : x.units ≠ y.units) :
    f.c.acts.all (Transfer.passes f) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have all := (List.all_eq_true ..).mp h
  exact diff (((Transfer.complete ..).mp (all x hx)).1.trans
    ((Transfer.complete ..).mp (all y hy)).1.symm)

namespace Old
def sample (n : Nat) : Transfer.File :=
  {Transfer.Trials.f with c := orderWork, agreement := ⟨20,30,true,true,n⟩}
def equal : Transfer.File :=
  {sample 1 with c := {orderWork with acts := [work,{sum with units := 1}]}}
end Old



theorem c0166_mixed (n : Nat) :
    Transfer.review {} (Old.sample n) cut [] = none ∧
    Transfer.review {} Old.equal cut [] = some (.afterTransfer (.selectOne 30)) ∧
    Transfer.review {} (Old.sample 1) cut [oral 1 10 20 work 8 1] =
      some (.afterTransfer (.claim (owes (Transfer.next (Old.sample 1)) work))) ∧
    Transfer.review {} (Old.sample 100) cut [oral 1 10 20 sum 8 1] =
      some (.afterTransfer (.claim (owes (Transfer.next (Old.sample 100)) sum))) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have bad := c0166_impossible (Old.sample n) work sum (by simp [Old.sample,orderWork])
    (by simp [Old.sample,orderWork]) (by decide)
  have initial : state {} (Old.sample n).c (Old.sample n).move.date
      (Transfer.prior (Old.sample n) []) = some (.free 10) := rfl
  rw [Transfer.review,initial]
  simp [bad,Transfer.pending]

structure Whole where
  c : Case
  m : Cession.Move
  fromParty : Person
  toParty : Person
  willGive : Bool
  willTake : Bool
  terms : Replacement.Attributes
  permitted : Bool
  deriving Repr, DecidableEq

def file (f : Whole) (n : Nat) : Transfer.File :=
  ⟨f.c,f.m,⟨f.fromParty,f.toParty,f.willGive,f.willTake,n⟩,f.terms,f.permitted⟩

def successor (f : Whole) : Case := {f.c with k := f.m.next}

def conveys (f : Whole) (a : Act) := Transfer.passes (file f a.units) a

def full (f : Whole) := f.c.acts.all (conveys f)

def Title (f : Whole) : Prop :=
  f.c.deal = f.m.deal ∧ f.c.debt = f.m.key ∧ f.c.d = f.m.debtor ∧ f.c.k = f.m.old ∧
  f.m.old ≠ f.m.next ∧ f.m.debtor ≠ f.m.next ∧ f.m.old ≠ f.m.debtor ∧
  f.fromParty = f.m.old ∧ f.toParty = f.m.next ∧ f.willGive = true ∧ f.willTake = true ∧
  f.permitted = true

theorem conveys_iff (f a) : conveys f a = true ↔ Title f ∧ 0 < a.units := by
  rw [conveys,Transfer.complete]
  simp [file,Transfer.source,Transfer.original,Transfer.next,Cession.Change,
    Cession.Trigger,Cession.Matches,Cession.count,← Cession.split_iff,owes,
    Moment.through,Title,Cession.splitAt,and_assoc]
  intros
  exact ⟨fun ⟨n,a,b,c,d,_,e⟩ => ⟨a,b,c,d,e,n⟩,
    fun ⟨a,b,c,d,e,n⟩ => ⟨n,a,b,c,d,n,e⟩⟩

theorem full_iff (f : Whole) (h : Admissible f.c) : full f = true ↔ Title f := by
  simp only [full,List.all_eq_true,conveys_iff]
  constructor
  · intro all
    have len := h.2.2.1
    cases l : f.c.acts with
    | nil => simp [l] at len
    | cons a as => exact (all a (by simp [l])).1
  · exact fun k a i => ⟨k,h.2.2.2.2.1 a i⟩

theorem projection (f : Whole) (n : Nat) (a : Act) (eq : a.units = n) :
    Transfer.passes (file f n) a = conveys f a := by subst n; rfl



theorem preserved (f : Whole) (a : Act) (h : full f = true) (i : a ∈ f.c.acts) :
    let z := file f a.units
    ∃ s, Cession.Change (Transfer.original z a) (Transfer.source z) f.m.date f.permitted s ∧
      s.prior.b.units = 0 ∧ s.acquired.b = owes (successor f) a ∧
      s.acquired.terms = f.terms ∧ s.source = f.m.id ∧ s.atDate = f.m.date ∧
      Cession.Content (owes f.c a) s.acquired.b := by
  obtain ⟨_,s,g,r,b⟩ := (Transfer.complete (file f a.units) a).mp
    ((List.all_eq_true ..).mp h a i)
  obtain ⟨_,_,u,v,w⟩ := Cession.immutable _ _ _ _ _ ((Cession.change_iff ..).mpr g)
  refine ⟨s,g,r,b,u,v,w,?_⟩
  rw [b]
  exact ((Cession.replace_iff (owes f.c a) _ .creditor f.m.next).mp rfl).1


inductive Reason where
  | defaultDebtor
  | granted (g : Grant)
  | debtorLate
  | returned (g : Grant)
  deriving Repr, DecidableEq

structure Power where
  person : Person
  reason : Reason
  deriving Repr, DecidableEq

def reason (v : View) (a : Case) (u : Moment) :=
  match a.grantTo.filter (fun g => admitted v.reading g.source) with
  | none => if u.through a.deadline then Reason.defaultDebtor else .debtorLate
  | some g => if u.through a.deadline then Reason.granted g else .returned g

def power (v : View) (a : Case) (u : Moment) : Power :=
  ⟨beforeChoice v.reading a u,reason v a u⟩

def ByDefault (v : View) (a : Case) :=
  a.grantTo = none ∨ (v.reading = .short ∧ ∃ w, a.grantTo = some ⟨.otherAct,w⟩)

def ByGrant (v : View) (a : Case) (g : Grant) :=
  a.grantTo = some g ∧ (v.reading = .citation ∨ g.source ≠ .otherAct)

def Authority (v : View) (a : Case) (u : Moment) (p : Power) : Prop :=
  match p.reason with
  | .defaultDebtor => ByDefault v a ∧ u.through a.deadline = true ∧ a.d = p.person
  | .debtorLate => ByDefault v a ∧ a.deadline.earlier u = true ∧ a.k = p.person
  | .granted g => ByGrant v a g ∧ u.through a.deadline = true ∧
      (match g.toWhom with | .creditor => a.k | .outsider z => z) = p.person
  | .returned g => ByGrant v a g ∧ a.deadline.earlier u = true ∧ a.d = p.person

theorem power_iff (v a u p) (h : Admissible a) :
    power v a u = p ↔ Authority v a u p := by
  have late : a.deadline.earlier u = true ↔ ¬u.through a.deadline = true := by
    rw [Moment.before_iff,Moment.through_iff]; omega
  have ne := Ne.symm h.1
  obtain ⟨who,r⟩ := p
  unfold power reason beforeChoice passes holder Authority ByDefault ByGrant
  cases e : a.grantTo with
  | none =>
    cases r <;> cases d : u.through a.deadline <;> simp [Option.filter,late,d]
  | some g =>
    obtain ⟨s,w⟩ := g
    have other (z : Person) (k : w = .outsider z) : z ≠ a.d :=
      (h.2.2.2.2.2 s z (by rw [e,k])).1
    by_cases yes : v.reading = .citation ∨ s ≠ .otherAct
    · have ok : admitted v.reading s = true := by simpa [admitted] using yes
      have no : ¬(v.reading = .short ∧ s = .otherAct) := by
        rintro ⟨a1,a2⟩; simp [a1,a2] at yes
      cases w with
      | creditor =>
        cases r <;> cases d : u.through a.deadline <;>
          simp [Option.filter,late,d,ne,ok,no,yes] <;> simp_all <;>
          exact ⟨fun ⟨m,rfl⟩ => ⟨⟨rfl,yes⟩,m⟩,fun ⟨⟨rfl,_⟩,m⟩ => ⟨m,rfl⟩⟩
      | outsider z =>
        have nz := other z rfl
        cases r <;> cases d : u.through a.deadline <;>
          simp [Option.filter,late,d,nz,ok,no,yes] <;> simp_all <;>
          exact ⟨fun ⟨m,rfl⟩ => ⟨⟨rfl,yes⟩,m⟩,fun ⟨⟨rfl,_⟩,m⟩ => ⟨m,rfl⟩⟩
    · have sh : v.reading = .short := by cases k : v.reading <;> simp_all
      have a1 : s = .otherAct := by simp at yes; exact yes.2
      subst s
      cases r <;> cases d : u.through a.deadline <;>
        simp [Option.filter,late,d,sh,admitted] <;> rintro rfl <;> simp

end Dogma.MixedElection
