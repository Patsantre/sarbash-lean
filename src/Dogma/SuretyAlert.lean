import Dogma.SuretyDocuments
import Dogma.WarningTrials
set_option autoImplicit false
namespace Dogma.Personal.Alert
open Secondary.Warning (DeliveryRecord Process Proper good informed duties)

def stages (breach claim : Option Moment) (t : Moment) :=
  (breach.any (·.through t),claim.any (·.through t))
theorem meaning (b c : Option Moment) (t : Moment) :
    ((stages b c t).1=true ↔ ∃ u, b=some u ∧ u.through t=true) ∧
    ((stages b c t).2=true ↔ ∃ u, c=some u ∧ u.through t=true) := by
  cases b <;> cases c <;> simp [stages,Option.any]

inductive Basis where | lawsuit | claim
  deriving Repr, DecidableEq
def summoned (p : Process) (t : Moment) (rs : List DeliveryRecord) :=
  p.suit.any (fun z => rs.any (fun e => good p e z.1 z.2 t))
def notice (w : Basis) (p : Process) (t : Moment) (ls rs : List DeliveryRecord) :=
  let sued := p.suit.any (fun z => z.2.earlier t && ls.any (fun e => good p e z.1 z.2 t))
  (w==Basis.claim && informed p t ls) || sued || summoned p t rs

theorem summoned_iff (p : Process) (t : Moment) (rs : List DeliveryRecord) :
    summoned p t rs=true ↔ ∃ k u, p.suit=some (k,u) ∧
      ∃ e ∈ rs, Proper p e k u t := by
  unfold summoned
  cases h : p.suit with
  | none => simp [Option.any]
  | some z => cases z;simp [Option.any,List.any_eq_true,Secondary.Warning.good_iff,and_assoc]

theorem notice_iff (w : Basis) (p : Process) (t : Moment) (ls rs : List DeliveryRecord) :
    notice w p t ls rs=true ↔
      (w=.claim ∧ ∃ e ∈ ls, Proper p e p.callId p.called t) ∨
      (∃ k u, p.suit=some (k,u) ∧ u.earlier t=true ∧ ∃ e ∈ ls, Proper p e k u t) ∨
      (∃ k u, p.suit=some (k,u) ∧ ∃ e ∈ rs, Proper p e k u t) := by
  unfold notice
  simp only [Bool.or_eq_true,Bool.and_eq_true,summoned_iff,or_assoc]
  cases h : p.suit with
  | none => simp [Option.any,informed,List.any_eq_true,Secondary.Warning.good_iff,and_assoc]
  | some z => cases z;simp [Option.any,informed,List.any_eq_true,Secondary.Warning.good_iff,and_assoc]

structure Defect where
  id : Key
  available : Moment
  deriving Repr, DecidableEq
structure Paper where
  id : Key
  reason : Key
  available : Moment
  forDefence : Bool
  forClaim : Bool
  deriving Repr, DecidableEq
inductive Subject where | objection | request
  deriving Repr, DecidableEq
inductive Consequence where | each | all
  deriving Repr, DecidableEq
structure Sent where
  sender : Person
  target : Person
  matter : Key
  id : Key
  received : Moment
  deriving Repr, DecidableEq

structure File where
  p : Process
  stop : Moment
  letters : List DeliveryRecord
  joined : List DeliveryRecord
  issues : List Defect
  proof : List Paper
  told : List Sent
  sent : List Sent
  agreement : Bool := false
  deriving Repr, DecidableEq

def sameMatter (p : Process) (e : Sent) :=
  (e.matter==p.callId && p.called.earlier e.received) ||
  p.suit.any (fun u => e.matter==u.1 && p.called.through u.2 && u.2.earlier e.received)

theorem sameMatter_iff (p : Process) (e : Sent) :
    sameMatter p e=true ↔ (e.matter=p.callId ∧ p.called.earlier e.received=true) ∨
      ∃ u, p.suit=some (e.matter,u) ∧ p.called.through u=true ∧ u.earlier e.received=true := by
  cases k : p.suit with
  | none => simp [sameMatter,k,Option.any]
  | some m =>
    obtain ⟨key,u⟩ := m
    simp [sameMatter,k,Option.any,and_assoc,eq_comm (a:=key) (b:=e.matter)]

def returned (f : File) (start : Moment) (id : Key) (xs : List Sent) :=
  xs.any fun e => e.sender==f.p.obligation.debt.debtor && e.target==f.p.obligation.additional &&
    sameMatter f.p e && e.id==id && start.through e.received &&
    e.received.earlier f.stop
theorem returned_iff (f start id xs) : returned f start id xs=true ↔
    ∃ e ∈ xs, e.sender=f.p.obligation.debt.debtor ∧ e.target=f.p.obligation.additional ∧
      sameMatter f.p e=true ∧ e.id=id ∧ start.through e.received=true ∧ e.received.earlier f.stop=true := by
  simp [returned,List.any_eq_true,and_assoc]

def needed (v : Subject) (f : File) (d : Defect) (x : Paper) :=
  x.reason==d.id && x.available.earlier f.stop &&
  (match v with | .objection => x.forDefence | .request => x.forClaim)
def disclosed (v : Subject) (f : File) (d : Defect) :=
  returned f d.available d.id f.told &&
  f.proof.all (fun x => !(needed v f d x) || returned f x.available x.id f.sent)
def due (w : Basis) (f : File) (d : Defect) :=
  notice w f.p f.stop f.letters f.joined && decide (d ∈ f.issues) && d.available.earlier f.stop

theorem complete (v : Subject) (f : File) (d : Defect) :
    disclosed v f d=true ↔ returned f d.available d.id f.told=true ∧
      ∀ x ∈ f.proof, needed v f d x=true → returned f x.available x.id f.sent=true := by
  simp only [disclosed,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨a,k⟩;refine ⟨a,?_⟩;intro x h m
    have z := k x h;simp [m] at z;assumption
  · rintro ⟨a,k⟩;refine ⟨a,?_⟩;intro x h
    cases m : needed v f d x <;> simp [k x h,m]

def fails (v : Subject) (w : Basis) (f : File) (d : Defect) :=
  due w f d && !(disclosed v f d)
def lost (v : Subject) (w : Basis) (r : Consequence) (f : File) (d : Defect)
    (against365 : Bool) :=
  against365 && !f.agreement && due w f d &&
  match r with
  | .each => !disclosed v f d
  | .all => f.issues.any (fails v w f)
theorem excluded (v : Subject) (w : Basis) (r : Consequence) (f : File) (d : Defect) (a : Bool) :
    lost v w r f d a=true ↔ a=true ∧ f.agreement=false ∧ due w f d=true ∧
      ((r=.each ∧ disclosed v f d=false) ∨
       (r=.all ∧ ∃ e ∈ f.issues, due w f e=true ∧ disclosed v f e=false)) := by
  cases r <;> simp [lost,fails,List.any_eq_true,and_assoc]

theorem noLetter (v : Subject) (w : Basis) (r : Consequence) (f : File) (d : Defect)
    (a : Bool) (h : notice w f.p f.stop f.letters f.joined=false) : lost v w r f d a=false := by
  simp [lost,due,h]
end Dogma.Personal.Alert
