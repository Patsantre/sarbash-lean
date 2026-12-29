import Dogma.CessionStatute
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Cession.Ban




inductive Reading where | systematic | isolated | actualOnly
  deriving DecidableEq, Repr
inductive Sales where | listed | cumulative
  deriving Repr, DecidableEq
def forced (v : Sales) (s : Sale) :=
  match v with
  | .listed => s.enforcement || s.bankruptcy
  | .cumulative => s.enforcement && s.bankruptcy

theorem forced_iff (v : Sales) (s : Sale) :
    forced v s = true ↔
      (v = .listed ∧ (s.enforcement = true ∨ s.bankruptcy = true)) ∨
      (s.enforcement = true ∧ s.bankruptcy = true) := by
  cases v <;> cases s with
  | mk a b => cases a <;> cases b <;> decide

structure Knowledge where
  proven : Bool
  shouldKnow : Bool
  deriving Repr, DecidableEq

structure Litigation where
  claimant : Person
  contested : Move
  filed : Moment
  upheld : Option Moment
  deriving Repr, DecidableEq

def suit (m : Move) (cut : Moment) (s : Litigation) :=
  s.claimant == m.debtor && s.contested == m &&
    m.date.through s.filed && s.filed.through cut

def upheld (m : Move) (cut : Moment) (s : Litigation) :=
  suit m cut s && s.upheld.any (fun d => s.filed.through d && d.through cut)

theorem decided_iff (m : Move) (cut : Moment) (s : Litigation) :
    upheld m cut s = true ↔
      s.claimant = m.debtor ∧ s.contested = m ∧ m.date.through s.filed = true ∧
      s.filed.through cut = true ∧ ∃ d, s.upheld = some d ∧
        s.filed.through d = true ∧ d.through cut = true := by
  unfold upheld;cases s.upheld <;> simp [suit,Option.any,and_assoc]

def contest (v : Reading) (cash broken : Bool) (i : Knowledge) :=
  broken && (!cash || v == Reading.isolated) &&
    (i.proven || (v != Reading.actualOnly && i.shouldKnow))

theorem contest_iff (v : Reading) (cash broken : Bool) (i : Knowledge) :
    contest v cash broken i = true ↔ broken = true ∧
      (cash = false ∨ v = .isolated) ∧
      (i.proven = true ∨ v ≠ .actualOnly ∧ i.shouldKnow = true) := by
  simp [contest,and_assoc]

structure Situation where
  ban : Bool
  release : Bool
  prepaidShort : Nat
  knowledge : Knowledge
  action : Option Litigation
  sale : Sale := ⟨false,false⟩
  deriving Repr, DecidableEq

def breach (u : Sales) (b : Situation) :=
  !forced u b.sale && ((b.ban && !b.release) || decide (0 < b.prepaidShort))

theorem breach_iff (u : Sales) (b : Situation) :
    breach u b = true ↔ forced u b.sale = false ∧
      ((b.ban = true ∧ b.release = false) ∨ 0 < b.prepaidShort) := by
  simp [breach]

structure Report where
  broken : Bool
  ground : Bool
  inSuit : Bool
  defeated : Bool
  terminateOnClause : Option Bool
  liabilityPreserved : Bool
  deriving Repr, DecidableEq

def assess (v : Reading) (u : Sales) (r : Right) (m : Move) (t : Moment) (b : Situation) :=
  let c := Foreign.cashBond r.b
  let s := decide (inspect r m t=.pass) && breach u b
  let g := contest v c s b.knowledge
  Report.mk s g (b.action.any (suit m t)) (g && b.action.any (upheld m t))
    (if c then some false else none) (c && s)

theorem occurred (v u r m t b) :
    (assess v u r m t b).broken=true ↔
    m.date.through t=true ∧ Matches r m ∧ 0<r.b.units ∧ r.char=.ordinary ∧
      breach u b=true := by
  simp [assess,pass_iff,and_assoc]

theorem pending (v u r m t b) (h : m.date.through t=false) :
    let z := assess v u r m t b
    z.broken=false ∧ z.ground=false ∧ z.defeated=false ∧ z.liabilityPreserved=false := by
  have no : inspect r m t ≠ .pass := fun e => by
    have p := ((pass_iff ..).mp e).1
    simp [h] at p
  simp [assess,no,contest]

theorem defeat (v : Reading) (u : Sales) (r : Right) (m : Move) (t : Moment) (b : Situation) :
    (assess v u r m t b).defeated = true ↔
      inspect r m t=.pass ∧ breach u b = true ∧ (Foreign.cashBond r.b = false ∨ v = .isolated) ∧
      (b.knowledge.proven = true ∨ v ≠ .actualOnly ∧ b.knowledge.shouldKnow = true) ∧
      ∃ s, b.action = some s ∧ upheld m t s = true := by
  cases f : b.action <;> simp [f,assess,contest_iff,Option.any,and_assoc]

theorem challengedMove (v u r m t b) (h : (assess v u r m t b).defeated = true) :
    ∃ s, b.action=some s ∧ s.contested=m ∧ s.claimant=m.debtor ∧
      ∃ k, s.upheld=some k ∧ s.filed.through k=true ∧ k.through t=true := by
  obtain ⟨_,_,_,_,s,a,d⟩ := (defeat ..).mp h
  obtain ⟨c,f,_,_,z⟩ := (decided_iff ..).mp d
  exact ⟨s,a,f,c,z⟩

theorem money (u : Sales) (r : Right) (m : Move) (t : Moment) (b : Situation)
    (cash : Foreign.cashBond r.b = true) :
    let z := assess .systematic u r m t b
    z.ground = false ∧ z.defeated = false ∧ z.terminateOnClause = some false ∧
      (z.liabilityPreserved = true ↔ inspect r m t=.pass ∧ breach u b = true) := by
  simp [assess,cash,contest]

theorem no_private_immunity (v : Reading) (r : Right) (m : Move) (t : Moment) (b : Situation)
    (h : b.sale.enforcement = true ∨ b.sale.bankruptcy = true) :
    let z := assess v .listed r m t b
    z.broken = false ∧ z.ground = false ∧ z.defeated = false := by
  have p : forced .listed b.sale = true := (forced_iff ..).mpr (.inl ⟨rfl,h⟩)
  simp [assess,contest,breach,p]




def procedure : Basis → Sale
  | .auction route _ _ _ => route
  | _ => ⟨false,false⟩



def confirmed (r : Right) (e : Event) (t : Moment) (b : Situation) :=
  b.sale==procedure e.cause && certain e t && decide (inspect r e.move t=.pass) &&
    dueTo r e.move e.cause && decide (0<count r e.cause)


def transaction : Basis → Bool
  | .agreement _ | .auction .. => true
  | _ => false

inductive Treatment where
  | noDeal
  | examined (report : Report)
  deriving Repr, DecidableEq

def Treatment.defeated : Treatment → Bool
  | .noDeal => false
  | .examined z => z.defeated

def Treatment.ground : Treatment → Option Bool
  | .noDeal => none
  | .examined z => some z.ground

def reviewBasis (v u r) (e : Event) (t b) :=
  if transaction e.cause then Treatment.examined (assess v u r e.move t b) else .noDeal

def resolved (v : Reading) (u : Sales) (r : Right) (e : Event) (t : Moment) (b : Situation) :=
  if confirmed r e t b then some (reviewBasis v u r e t b) else none

def outcome (v : Reading) (u : Sales) (r : Right) (e : Event) (t : Moment)
    (b : Situation) (other : Bool) :=
  change r e t (decide (b.sale=procedure e.cause) && other && !(reviewBasis v u r e t b).defeated)

theorem outcome_iff (v : Reading) (u : Sales) (r : Right) (e : Event) (t : Moment)
    (b : Situation) (other : Bool) (s : Share) :
    outcome v u r e t b other = some s ↔
    Change r e t true s ∧ b.sale=procedure e.cause ∧ other = true ∧ (reviewBasis v u r e t b).defeated = false := by
  simp only [outcome,change_iff,Change,Bool.and_eq_true]
  simp [and_assoc,and_comm,and_left_comm]

theorem priority (salePrice preferred other : Nat) (h : other ≤ salePrice - min salePrice preferred) :
    other+min salePrice preferred ≤ salePrice ∧
      (preferred ≥ salePrice → other = 0) := by omega
end Dogma.Cession.Ban
