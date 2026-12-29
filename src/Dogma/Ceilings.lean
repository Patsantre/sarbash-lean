import Dogma.GuaranteeCeiling
import Dogma.Redress
set_option autoImplicit false
namespace Dogma.Redress.Cap

inductive Measure where | losses | penalty deriving Repr, DecidableEq
inductive Scope where | kind (k : Key) | activity (k : Key) | breach (kind : Key) (what : Breach) deriving Repr, DecidableEq
structure Law where
  id : Key
  area : Scope
  item : Measure
  upper : Option Nat
  actualOnly : Bool
  deriving DecidableEq, Repr
structure Entry where
  incident : Incident
  kind : Key
  activity : Key
  actual : Nat
  profit : Nat
  publicNeed : Bool
  highRisk : Bool
  deriving DecidableEq, Repr

def covers (e : Entry) (s : Law) :=
  s.item==Measure.losses && (s.area==Scope.kind e.kind || s.area==Scope.activity e.activity ||
    (s.area==Scope.breach e.kind e.incident.kind && e.incident.kind != Breach.none))
def selected (e : Entry) (s : Option Law) := s.filter (covers e)
def full (e : Entry) := e.actual + e.profit
def statutory (e : Entry) (s : Option Law) :=
  match selected e s with
  | none => full e
  | some u =>
    let n := if u.actualOnly then e.actual else full e
    min n (u.upper.getD n)

theorem match_iff (e s u) : selected e s=some u ↔
    s=some u ∧ u.item=.losses ∧ (u.area=.kind e.kind ∨ u.area=.activity e.activity ∨
      (u.area=.breach e.kind e.incident.kind ∧ e.incident.kind≠.none)) := by
  cases s <;> simp [selected,Option.filter,covers,and_assoc,or_assoc]
  constructor
  · rintro ⟨m,h,rfl⟩; exact ⟨rfl,m,h⟩
  rintro ⟨rfl,m,h⟩; exact ⟨m,h,rfl⟩

theorem outside (e s) (h : s.item=Measure.penalty) : statutory e (some s)=full e := by
  simp [statutory,selected,Option.filter,covers,h]
theorem purpose (e s x y) :
    statutory {e with publicNeed:=x,highRisk:=y} s=statutory e s := by
  rfl
theorem maximum (e s) : statutory e s≤full e := by
  unfold statutory full
  cases selected e s with
  | none => exact Nat.le_refl _
  | some u =>
    apply Nat.le_trans (Nat.min_le_left _ _)
    cases h : u.actualOnly <;> simp [full,h] <;> omega

inductive Reach where | author | common deriving Repr, DecidableEq
structure Clause where
  deal : Deal
  debt : Key
  beneficiary : Person
  byParty : Person
  cap : Nat
  signed : Moment
  adhesion : Bool
  consumer : Bool
  intent : Bool
  otherBar : Bool
  deriving Repr, DecidableEq

def parties (b : Bond) (c : Clause) :=
  c.deal==b.deal && c.debt==b.key && c.beneficiary==b.debtor && c.byParty==b.creditor

def addresses (e : Entry) (c : Clause) :=
  parties e.incident.debt c && e.incident.kind != Breach.none
def effective (e : Entry) (c : Clause) (t : Moment) :=
  e.incident.event.through t && c.signed.through t && addresses e c



def protectedAmount (e : Entry) (s : Option Law) :=
  (selected e s).any fun u =>
    (u.area==Scope.kind e.kind || u.area==Scope.breach e.kind e.incident.kind) &&
      (u.upper.isSome || u.actualOnly)
theorem protected_iff (e s) : protectedAmount e s=true ↔
    ∃ u, selected e s=some u ∧
      (u.area=.kind e.kind ∨ u.area=.breach e.kind e.incident.kind) ∧
      (u.upper.isSome=true ∨ u.actualOnly=true) := by
  cases h : selected e s <;> simp [protectedAmount,h,Option.any]

def protectedCase (v : Reach) (c : Clause) := c.consumer || (v==.author && c.adhesion)
def before (e : Entry) (c : Clause) := addresses e c && c.signed.earlier e.incident.event
def evades (s : Option Law) (c : Clause) := (s.bind Law.upper).all (fun n => decide (c.cap<n))
def void400 (v : Reach) (e : Entry) (s : Option Law) (c : Clause) :=
  before e c && protectedAmount e s && evades (selected e s) c && protectedCase v c


def priorRestriction (b : Bond) (c : Clause) (cut : Moment) :=
  parties b c && c.signed.through cut && c.intent
def void401 (e : Entry) (c : Clause) :=
  parties e.incident.debt c && c.signed.earlier e.incident.event && c.intent

theorem prior_iff (b c t) : priorRestriction b c t=true ↔
    c.deal=b.deal ∧ c.debt=b.key ∧ c.beneficiary=b.debtor ∧ c.byParty=b.creditor ∧
    c.signed.through t=true ∧ c.intent=true := by
  simp [priorRestriction,parties,and_assoc]

theorem anyKind (e c k) :
    void401 {e with incident:={e.incident with kind:=k}} c=void401 e c := rfl
def barred (v : Reach) (e : Entry) (s : Option Law) (c : Clause) :=
  void400 v e s c || void401 e c || c.otherBar

def due (v : Reach) (e : Entry) (s : Option Law) (c : Clause) (t : Moment) :=
  let n := statutory e s
  if effective e c t && !barred v e s c then min n c.cap else n

theorem status (v e s c) : void400 v e s c=true ↔
    before e c=true ∧ protectedAmount e s=true ∧
    evades (selected e s) c=true ∧ (c.consumer=true ∨ v=.author ∧ c.adhesion=true) := by
  simp [void400,protectedCase,and_assoc]
theorem dispute (e s c) : (void400 .author e s c=true ∧ void400 .common e s c=false) ↔
    before e c=true ∧ protectedAmount e s=true ∧ evades (selected e s) c=true ∧
    c.consumer=false ∧ c.adhesion=true := by
  cases a : before e c <;> cases m : protectedAmount e s <;>
    cases d : evades (selected e s) c <;> cases u : c.consumer <;> cases b : c.adhesion <;>
    simp [void400,protectedCase,a,m,d,u,b]
theorem both (v e s c) (x : void400 v e s c=true) (y : c.intent=true) :
    void401 e c=true ∧ barred v e s c=true := by
  have z := ((status ..).mp x).1
  simp only [before,addresses,Bool.and_eq_true] at z
  simp [void401,z.1.1,z.2,y,barred,x]

theorem identified (v e s c) (h : void400 v e s c=true ∨ void401 e c=true) :
    c.deal=e.incident.debt.deal ∧ c.debt=e.incident.debt.key ∧
    c.beneficiary=e.incident.debt.debtor ∧ c.byParty=e.incident.debt.creditor ∧
    c.signed.earlier e.incident.event=true := by
  have q : parties e.incident.debt c=true ∧ c.signed.earlier e.incident.event=true := by
    rcases h with h|h
    · have k := ((status ..).mp h).1
      simp only [before,addresses,Bool.and_eq_true] at k
      exact ⟨k.1.1,k.2⟩
    · exact (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1
  simpa [parties,and_assoc] using q

theorem actual (e c t) (h : effective e c t=true) : e.incident.kind≠.none := by
  simp only [effective,addresses,Bool.and_eq_true,bne_iff_ne] at h
  exact h.2.2

theorem reduced (v e s c t n) (small : n<statutory e s) :
    due v e s c t=n ↔ effective e c t=true ∧ void400 v e s c=false ∧
    void401 e c=false ∧ c.otherBar=false ∧ c.cap=n := by
  have ok : due v e s c t=n ↔ (effective e c t && !barred v e s c)=true ∧ c.cap=n := by
    unfold due
    split <;> rename_i h <;> simp [h] <;> omega
  simp [ok,barred,and_assoc]
theorem after (v e s c t) (later : e.incident.event.through c.signed=true)
    (ok : effective e c t=true) (free : c.otherBar=false) :
    due v e s c t=min (statutory e s) c.cap := by
  have h : before e c=false := by
    rw [← Bool.not_eq_true]
    simp only [before,Bool.and_eq_true,Moment.before_iff,Moment.through_iff] at later ⊢
    intro k; omega
  have notPrior : c.signed.earlier e.incident.event=false := by
    rw [←Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at later
    omega
  simp [due,barred,void400,void401,h,ok,free,notPrior]
end Dogma.Redress.Cap
