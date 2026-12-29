import Dogma.Liability
set_option autoImplicit false
namespace Dogma.Redress.Fault
inductive Result where
  | lawful | diligent | force | below | culpable | burden | risk | pending | inconsistent
  deriving DecidableEq, Repr

def liable : Result → Evidence
  | .pending => .unknown
  | .inconsistent => .conflict
  | .culpable | .burden | .risk => .yes
  | _ => .no

def responsibility (s : Standard) (d : Evidence) (g : Option Degree)
    (blocked closed : Bool) : Result :=
  if d==.conflict || (g.isSome && (d==.yes || blocked)) then .inconsistent
  else if blocked then .force
  else match s with
    | .grave =>
      match g with
      | some .simple => .below
      | some _ => .culpable
      | none => if d==.yes then .below else .pending
    | .fault =>
      if d==.yes then .diligent else if g.isSome then .culpable
      else if closed then .burden else .pending
    | .risk =>
      if g.isSome then .culpable else if closed then .risk else .pending

theorem proof (d g b c) : responsibility .fault d g b c=.burden ↔
    (d=.unknown ∨ d=.no) ∧ g=none ∧ b=false ∧ c=true := by
  cases d <;> cases g <;> cases b <;> cases c <;> simp [responsibility]
theorem established (d g b c) : responsibility .fault d g b c=.culpable ↔
    (d=.unknown ∨ d=.no) ∧ g.isSome=true ∧ b=false := by
  cases d <;> cases g <;> cases b <;> cases c <;> simp [responsibility]

theorem anyFault (d g c) (h : d≠.conflict) (k : d≠.yes) :
    responsibility .fault d (some g) false c=.culpable := by
  cases d <;> simp_all [responsibility]
theorem grave (g c) :
    liable (responsibility .grave .no (some g) false c)=.yes ↔
      g=.gross ∨ g=.deliberate := by
  cases g <;> cases c <;> decide
theorem business (d g f c) :
    responsibility .risk d g f c=.risk ↔
    d≠.conflict ∧ g=none ∧ f=false ∧ c=true := by
  cases d <;> cases g <;> cases f <;> cases c <;> simp [responsibility]

structure File where
  facts : Facts
  breach : Incident
  wrongful : Finding
  grade : Option (Moment × Degree)
  review : Review
  events : List Event
  close : Option Moment
  deriving Repr, DecidableEq

def degree (a : File) (k : Moment) :=
  (a.grade.filter fun p => p.1.through k).map Prod.snd

def prematureFinding (s : Moment) (f : Finding) :=
  f.fact != Evidence.unknown && f.atTime.earlier s




def inIssue (i : Incident) (t : Moment) (e : Event) :=
  e.deal==i.debt.deal && e.obligation==i.debt.key && e.cause==Cause.external &&
  e.start.through i.event &&
  (e.stop.all (i.event.earlier ·) || e.stop.any (·.earlier e.start)) &&
  (visible e.extraordinary t != .unknown || visible e.unavoidable t != .unknown ||
     visible e.makesImpossible t != .unknown)
def obstacleRows (i : Incident) (t : Moment) (es : List Event) :=
  es.filter (inIssue i t)
def aliases : List Event → Bool
  | [] => false
  | e :: es => es.any (fun x => x.start==e.start && x.cause==e.cause) || aliases es

def defective (i : Incident) (t : Moment) (v : Strength) (e : Event) :=
  inIssue i t e &&
  (e.stop.any (·.earlier e.start) || visible e.extraordinary t==.conflict ||
   visible e.unavoidable t==.conflict || visible e.makesImpossible t==.conflict ||
    (v==.addedControl && visible e.beyond t==.conflict) ||
    (e.start.through i.event && (prematureFinding e.start e.extraordinary ||
      prematureFinding e.start e.unavoidable || prematureFinding e.start e.makesImpossible ||
      (v==.addedControl && prematureFinding e.start e.beyond))))



def attributed (a : File) :=
  a.breach.debt.debtor != a.breach.debt.creditor && a.breach.event.through a.wrongful.atTime

theorem attributed_iff (a : File) : attributed a=true ↔
    a.breach.debt.debtor≠a.breach.debt.creditor ∧ a.breach.event.through a.wrongful.atTime=true := by
  simp [attributed]



def invalidRecord (a : File) (t : Moment) :=
  a.grade.any (fun p => p.1.earlier a.breach.event) ||
    ((a.wrongful.fact==.yes || a.wrongful.fact==.no) && !attributed a) ||
    aliases (obstacleRows a.breach (record a.close t) a.events)

def resolve (u : View) (v : Strength) (a : File) (t : Moment) :=
  let i := a.breach
  let k := record a.close t
  if !i.event.through t || a.close.any (·.earlier i.event) || invalidRecord a t then Result.inconsistent
  else if i.kind==Breach.none then .lawful
  else match visible a.wrongful k with
  | .unknown => .pending
  | .conflict => .inconsistent
  | .no => .lawful
  | .yes =>
    if a.events.any (defective i k v) then .inconsistent else
    responsibility (standard u a.facts i.event) (care a.review k)
      (degree a k) (a.events.any (force v i k)) (locked a.close t)

def Regular (a : File) (t : Moment) :=
  a.breach.event.through t=true ∧ a.close.any (·.earlier a.breach.event)=false ∧
    invalidRecord a t=false
theorem lawful (u v a t) (h : Regular a t) : resolve u v a t=.lawful ↔
    a.breach.kind=.none ∨ visible a.wrongful (record a.close t)=.no := by
  simp only [resolve,h.1,h.2.1,h.2.2]
  cases a.breach.kind <;> cases visible a.wrongful (record a.close t) <;> simp
  all_goals unfold responsibility
  all_goals repeat' first | split | contradiction | exact nofun

set_option maxHeartbeats 900000 in
theorem forceWins (s d g b c) : responsibility s d g b c=.force ↔
    d≠.conflict ∧ g=none ∧ b=true := by
  cases d <;> cases g with
  | none => cases b <;> cases s <;> cases c <;> decide
  | some g => cases g <;> cases b <;> cases s <;> cases c <;> decide

theorem excuse (u v a t) (h : Regular a t) (p : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false) :
    resolve u v a t=.force ↔
    care a.review (record a.close t)≠.conflict ∧ degree a (record a.close t)=none ∧
      ∃ e ∈ a.events, force v a.breach (record a.close t) e=true := by
  simp [resolve,h.1,h.2.1,h.2.2,p,w,ok,forceWins,List.any_eq_true]

def award (u v a t) (l : Loss) :=
  match liable (resolve u v a t) with
  | .yes => consequence a.breach t l true
  | _ => none

theorem attach (u v a t l b) : award u v a t l=some b ↔
    liable (resolve u v a t)=.yes ∧ Interest a.breach t l ∧ l.id≠a.breach.debt.key ∧
    newDuty a.breach l=b := by
  cases h : liable (resolve u v a t) <;> simp [award,h,cause]




inductive Test where | sufficient | exhaustive deriving Repr, DecidableEq
def interpreted (r : Test) (u : View) (a : File) (t : Moment) :=
  let k := record a.close t
  if r==Test.exhaustive && standard u a.facts a.breach.event==Standard.fault &&
      care a.review k==Evidence.no && (degree a k).isNone then
    {a with grade:=some (k,.simple)}
  else a
def evaluate (r u v a t) := resolve u v (interpreted r u a t) t
theorem literal (u v a t) : evaluate .sufficient u v a t=resolve u v a t := by
  simp [evaluate,interpreted]
theorem sameUnless (r u v) (a : File) (t) (h : care a.review (record a.close t) ≠ .no) :
    evaluate r u v a t=resolve u v a t := by
  simp [evaluate,interpreted,h]
theorem noConverse (u v a t)
    (h : Regular a t) (p : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault)
    (d : care a.review (record a.close t)=.no) (g : degree a (record a.close t)=none)
    (outside : a.events.any (force v a.breach (record a.close t))=false) :
    evaluate .sufficient u v a t=if locked a.close t then .burden else .pending := by
  rw [literal]
  simp [resolve,h.1,h.2.1,h.2.2,p,w,ok,std,d,g,outside,responsibility]

theorem premature (u v a t g s) (given : a.grade = some (s,g))
    (early : s.earlier a.breach.event=true) : resolve u v a t=.inconsistent := by
  simp [resolve,invalidRecord,given,Option.any,early]

theorem careAt (r : Review) (t : Moment) : care r t=.yes ↔
    visible r.diligence t=.yes ∧ visible r.allMeasures t=.yes := by
  unfold care
  cases visible r.diligence t <;> cases visible r.allMeasures t <;> decide

theorem diligence_iff (u v a t)
    (h : Regular a t) (p : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault)
    (g : degree a (record a.close t)=none)
    (outside : a.events.any (force v a.breach (record a.close t))=false) :
    evaluate .sufficient u v a t=.diligent ↔
    visible a.review.diligence (record a.close t)=.yes ∧
      visible a.review.allMeasures (record a.close t)=.yes := by
  rw [literal,←careAt]
  simp [resolve,h.1,h.2.1,h.2.2,p,w,ok,std,g,outside]
  cases care a.review (record a.close t) <;> cases locked a.close t <;> decide

def bearsBurden (u v a t) :=
  if attributed a=true ∧ resolve u v a t=.burden then some a.breach.debt.debtor else none

theorem burden_iff (u v a t x)
    (h : Regular a t) (p : a.breach.kind≠.none)
    (w : visible a.wrongful (record a.close t)=.yes)
    (ok : a.events.any (defective a.breach (record a.close t) v)=false)
    (std : standard u a.facts a.breach.event=.fault) :
    bearsBurden u v a t=some x ↔
    attributed a=true ∧ (care a.review (record a.close t)=.unknown ∨
      care a.review (record a.close t)=.no) ∧ degree a (record a.close t)=none ∧
    a.events.any (force v a.breach (record a.close t))=false ∧
    locked a.close t=true ∧ a.breach.debt.debtor=x := by
  have link : bearsBurden u v a t=some x ↔
      (attributed a=true ∧ resolve u v a t=.burden) ∧ a.breach.debt.debtor=x := by
    unfold bearsBurden; split <;> simp_all
  rw [link]
  simp [resolve,h.1,h.2.1,h.2.2,p,w,ok,std,proof,and_assoc]

end Dogma.Redress.Fault
