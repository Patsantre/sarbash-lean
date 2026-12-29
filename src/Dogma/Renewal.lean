import Dogma.UnityRoles
import Dogma.BackingEnd
import Dogma.SuretyAmendment
set_option autoImplicit false
namespace Dogma.Renewal

inductive Kind where
  | ownership | use | loan | rent | labour | service | other (k : Nat)
  deriving Repr, DecidableEq

structure Terms where
  b : Bond
  kind : Kind
  due : Moment
  deriving Repr, DecidableEq


def another (a b : Terms) :=
  a.kind != b.kind || a.b.conduct != b.b.conduct || a.b.object != b.b.object ||
  a.b.units != b.b.units || a.due != b.due

def Different (a b : Terms) :=
  a.kind≠b.kind ∨ a.b.conduct≠b.b.conduct ∨ a.b.object≠b.b.object ∨
    a.b.units≠b.b.units ∨ a.due≠b.due

inductive Reading where | broad | strict
  deriving Repr, DecidableEq
def sufficient (r : Reading) (a b : Terms) :=
  match r with | .broad => another a b | .strict => a.kind != b.kind

theorem meaning (r a b) :
    sufficient r a b = true ↔ Different a b ∧ (r=.strict → a.kind≠b.kind) := by
  cases r <;> by_cases u : a.kind=b.kind <;>
    simp [sufficient,another,Different,u,or_assoc]

structure Speech where
  speaker : Person
  first : Terms
  second : Terms
  effective : Moment
  accepts : Bool
  displaces : Bool
  when : Moment
  deriving Repr, DecidableEq

structure Pact where
  first : Terms
  second : Terms
  effective : Moment
  fromDebtor : Speech
  fromCreditor : Speech
  form : Bool
  essential : Bool
  barred : Bool
  unsuitable : Bool
  deriving Repr, DecidableEq

def agrees (p : Pact) (x : Person) (s : Speech) :=
  s.speaker==x && s.first==p.first && s.second==p.second && s.effective==p.effective &&
    s.when.through p.effective && s.accepts && s.displaces

def Will (p : Pact) (x : Person) (s : Speech) :=
  s.speaker=x ∧ s.first=p.first ∧ s.second=p.second ∧ s.effective=p.effective ∧
    s.when.through p.effective=true ∧ s.accepts=true ∧ s.displaces=true
theorem will (p x s) : agrees p x s=true ↔ Will p x s := by simp [agrees,Will,and_assoc]

def available (p : Pact) (c : Moment) :=
  let a := p.first.b
  let b := p.second.b
  a.debtor != a.creditor && a.debtor == b.debtor && a.creditor == b.creditor &&
  a.key != b.key && decide (0<a.units ∧ 0<b.units) && p.effective.through c &&
  agrees p a.debtor p.fromDebtor && agrees p a.creditor p.fromCreditor &&
  p.form && p.essential && !p.barred && !p.unsuitable

def Common (p : Pact) (c : Moment) :=
  p.first.b.debtor≠p.first.b.creditor ∧ p.first.b.debtor=p.second.b.debtor ∧
  p.first.b.creditor=p.second.b.creditor ∧ p.first.b.key≠p.second.b.key ∧
  0<p.first.b.units ∧ 0<p.second.b.units ∧ p.effective.through c=true ∧
  Will p p.first.b.debtor p.fromDebtor ∧ Will p p.first.b.creditor p.fromCreditor ∧
  p.form=true ∧ p.essential=true ∧ p.barred=false ∧ p.unsuitable=false

def renew (r : Reading) (p : Pact) (c : Moment) :=
  available p c && sufficient r p.first p.second

theorem common_iff (p c) : available p c=true ↔ Common p c := by
  simp [available,Common,will,and_assoc]

theorem qualifies (r p c) :
    renew r p c=true ↔ Common p c ∧ Different p.first p.second ∧
    (r=.strict → p.first.kind≠p.second.kind) := by
  simp only [renew,Bool.and_eq_true,common_iff,meaning]

theorem contents (r p c) (h : renew r p c=true) :
    p.fromDebtor.first=p.first ∧ p.fromDebtor.second=p.second ∧
    p.fromCreditor.first=p.first ∧ p.fromCreditor.second=p.second ∧
    p.fromDebtor.effective=p.effective ∧ p.fromCreditor.effective=p.effective := by
  obtain ⟨⟨_,_,_,_,_,_,_,d,k,_⟩,_⟩ := (qualifies ..).mp h
  exact ⟨d.2.1,d.2.2.1,k.2.1,k.2.2.1,d.2.2.2.1,k.2.2.2.1⟩

theorem divergence (p c) :
    renew .broad p c≠renew .strict p c ↔
      Common p c ∧ Different p.first p.second ∧ p.first.kind=p.second.kind := by
  by_cases v : p.first.kind=p.second.kind
  · have u : renew .strict p c=false := by simp [renew,sufficient,v]
    rw [u];simp [qualifies,v]
  · have g := (bne_iff_ne ..).mpr v
    simp [renew,sufficient,another,v,g]

inductive Motive where | hardToPay | changeOfNeed | otherwise
  deriving Repr, DecidableEq
structure Context where
  proposedBy : Person
  why : Motive
  pact : Pact
  deriving Repr, DecidableEq

def decision (r : Reading) (a : Context) (c : Moment) := renew r a.pact c

theorem motive (r x y c) (h : x.pact=y.pact) : decision r x c=decision r y c := by
  simp [decision,h]



def scenarios (r : Reading) (p : Pact) (c : Moment) (d k : Evidence) :=
  d.options.bind fun x => k.options.map fun y =>
    renew r {p with fromDebtor:={p.fromDebtor with displaces:=x},
                    fromCreditor:={p.fromCreditor with displaces:=y}} c

theorem scenarios_iff (r p c d k z) :
    z ∈ scenarios r p c d k ↔ ∃ x y, d.allows x=true ∧ k.allows y=true ∧
      renew r {p with fromDebtor:={p.fromDebtor with displaces:=x},
                      fromCreditor:={p.fromCreditor with displaces:=y}} c=z := by
  simp only [scenarios,Joint.collect,List.mem_map,Evidence.option_iff]
  constructor
  · rintro ⟨x,h,y,g,u⟩;exact ⟨x,y,h,g,u⟩
  · rintro ⟨x,y,h,g,u⟩;exact ⟨x,h,y,g,u⟩
end Dogma.Renewal
