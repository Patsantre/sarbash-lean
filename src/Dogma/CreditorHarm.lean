import Dogma.Cooperate
import Dogma.Staff
set_option autoImplicit false
namespace Dogma.Redress.Cooperate

inductive Role where | law | act | mandate deriving Repr, DecidableEq
structure Agent where
  who : Person
  byWhom : Person
  deal : Deal
  debt : Key
  role : Role
  implicated : Bool
  notResponsible : Fault.Finding
  deriving Repr, DecidableEq

def related (b : Bond) (z : Agent) :=
  z.byWhom==b.creditor && z.deal==b.deal && z.debt==b.key && z.implicated &&
    z.who != b.creditor && z.who != b.debtor

inductive Reading where | all | alone deriving Repr, DecidableEq
structure Defence where
  personal : Fault.Finding
  agents : List Agent
  close : Option Moment
  deriving Repr, DecidableEq
namespace Receiver


def finding (start : Moment) (f : Fault.Finding) :=
  if start.through f.atTime then f else {f with fact:=.unknown}

theorem dated (start k f) : Fault.visible (finding start f) k=.yes ↔
    f.atTime.inside start k=true ∧ f.fact=.yes := by
  cases a : start.through f.atTime <;> cases b : f.atTime.through k <;>
    simp [finding,Fault.visible,Moment.inside,a,b]

end Receiver

def Agent.atEvent (start : Moment) (p : Agent) :=
  {p with notResponsible:=Receiver.finding start p.notResponsible}

def Defence.atEvent (start : Moment) (d : Defence) : Defence :=
  ⟨Receiver.finding start d.personal,d.agents.map (Agent.atEvent start),d.close⟩

theorem Receiver.filtered (start f) : finding start (finding start f)=finding start f := by
  cases a : start.through f.atTime <;> simp [finding,a]

theorem Defence.again (s d) : atEvent s (atEvent s d)=atEvent s d := by
  have h (z : Agent) : Agent.atEvent s (Agent.atEvent s z)=Agent.atEvent s z := by
    simp [Agent.atEvent,Receiver.filtered]
  change Defence.mk _ ((d.agents.map (Agent.atEvent s)).map (Agent.atEvent s)) _ = _
  simp only [atEvent,Receiver.filtered,List.map_map,Function.comp_def,h]



def individual (b : Bond) (t : Moment) (who : Person) : List Agent → Evidence
  | [] => .unknown
  | z::xs =>
    if related b z && z.who==who then
      (Fault.visible z.notResponsible t).meet (individual b t who xs)
    else individual b t who xs

theorem individual_iff (b t p xs k) : (individual b t p xs).allows k=true ↔
    ∀ a ∈ xs, related b a=true → a.who=p → (Fault.visible a.notResponsible t).allows k=true := by
  induction xs with
  | nil => simp [individual,Evidence.allows]
  | cons z xs ih =>
    cases h : related b z <;> by_cases e : z.who=p <;>
      simp [individual,h,e,Evidence.meet_iff,ih]

def allRoles (b : Bond) (t : Moment) (records : List Agent) : List Agent → Evidence
  | [] => .yes
  | z::xs =>
    if related b z then Actors.hinge (individual b t z.who records) (allRoles b t records xs)
    else allRoles b t records xs

def everyone (b : Bond) (t : Moment) (xs : List Agent) := allRoles b t xs xs

theorem roles_iff (b t records xs) : allRoles b t records xs=.yes ↔
    ∀ z ∈ xs, related b z=true → individual b t z.who records=.yes := by
  induction xs with
  | nil => simp [allRoles]
  | cons y ys ih =>
    cases g : related b y <;> simp [allRoles,g,Actors.verified,ih]

theorem everyone_iff (b t xs) : everyone b t xs=.yes ↔
    ∀ z ∈ xs, related b z=true → individual b t z.who xs=.yes := roles_iff ..

theorem clash (b t records xs a) (member : a ∈ xs) (ok : related b a=true)
    (bad : individual b t a.who records=.conflict) : allRoles b t records xs=.conflict := by
  induction xs with
  | nil => cases member
  | cons y ys ih =>
    rw [allRoles]
    rcases List.mem_cons.mp member with eq | tail
    · subst y; simp [ok,bad,Actors.hinge]
    · cases related b y <;> simp [ih tail,Actors.hinge]

theorem contradictory (b t xs a d) (ha : a ∈ xs) (hd : d ∈ xs)
    (ra : related b a=true) (rd : related b d=true) (same : a.who=d.who)
    (y : Fault.visible a.notResponsible t=.yes) (n : Fault.visible d.notResponsible t=.no) :
    everyone b t xs=.conflict := by
  apply clash b t xs xs a ha ra
  have neg (k) : (individual b t a.who xs).allows k ≠ true := by
    intro h
    have g := (individual_iff ..).mp h
    have i := g a ha ra rfl
    have j := g d hd rd same.symm
    cases k <;> simp [y,n,Evidence.allows] at i j
  have l := neg false
  have r := neg true
  cases e : individual b t a.who xs <;> simp [e,Evidence.allows] at l r ⊢

def exempt (v : Reading) (b : Bond) (t : Moment) (d : Defence) :=
  let k := Fault.record d.close t
  Actors.hinge (Fault.visible d.personal k)
    (if v==Reading.all then everyone b k d.agents else .yes)

theorem full (b t d) : exempt .all b t d=.yes ↔
    Fault.visible d.personal (Fault.record d.close t)=.yes ∧
    ∀ z ∈ d.agents, related b z=true → individual b (Fault.record d.close t) z.who d.agents=.yes := by
  simp [exempt,Actors.verified,everyone_iff]

def liable (v b t d) :=
  match exempt v b t d with
  | .no => Evidence.yes | .yes => .no | .conflict => .conflict
  | .unknown => if Fault.locked d.close t then .yes else .unknown

theorem burden (v b t d) : liable v b t d=.yes ↔
    exempt v b t d=.no ∨ exempt v b t d=.unknown ∧ Fault.locked d.close t=true := by
  cases h : exempt v b t d <;> cases k : Fault.locked d.close t <;> simp [liable,h,k]



def reverse (b : Bond) (start : Moment) : Incident :=
  ⟨{b with creditor:=b.debtor,debtor:=b.creditor},start,.missing⟩

def recover (v : Reading) (c : Delay.Calendar) (n : Nat) (start t : Moment)
    (d : Defence) (l : Loss) :=
  if Delay.creditor c n start && !d.close.any (·.earlier start)
  then consequence (reverse c.debt start) t l (liable v c.debt t (d.atEvent start)==Evidence.yes)
  else none

theorem remedy (v c n s t d l z) : recover v c n s t d l=some z ↔
    Delay.creditor c n s=true ∧ d.close.any (·.earlier s)=false ∧ Interest (reverse c.debt s) t l ∧
    (exempt v c.debt t (d.atEvent s)=.no ∨
      exempt v c.debt t (d.atEvent s)=.unknown ∧ Fault.locked d.close t=true) ∧
    l.id≠c.debt.key ∧ newDuty (reverse c.debt s) l=z := by
  unfold recover
  rw [Defects.if_result,cause]
  simp [burden,reverse,and_assoc,Defence.atEvent]

theorem inverted (v c n s t d l z) (a : recover v c n s t d l=some z) :
    z.creditor=c.debt.debtor ∧ z.debtor=c.debt.creditor ∧ z.units=l.units ∧ z.key≠c.debt.key := by
  obtain ⟨_,_,_,_,k,rfl⟩ := (remedy ..).mp a
  exact ⟨rfl,rfl,rfl,k⟩

def restricted (c : Delay.Calendar) (n : Nat) (s t : Moment) (d : Defence)
    (l : Loss) (clause : Cap.Clause) : Option Nat := do
  let z ← recover .all c n s t d l
  let file : Cap.Entry := ⟨reverse c.debt s,0,0,z.units,0,false,false⟩
  some (Cap.due .author file none clause t)

theorem restriction (c n s t d l clause x) :
    restricted c n s t d l clause=some x ↔
      ∃ z, recover .all c n s t d l=some z ∧
      Cap.due .author ⟨reverse c.debt s,0,0,z.units,0,false,false⟩ none clause t=x := by
  simp [restricted,bind,Option.bind_eq_some]
end Dogma.Redress.Cooperate
