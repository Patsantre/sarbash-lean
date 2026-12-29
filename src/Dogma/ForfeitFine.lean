import Dogma.ForfeitBinding
import Dogma.DelayEdge



set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Fine
open Redress
open Redress.Delay (Calendar)
open Redress.Delay.Edge (entries mark)

def overdue (c : Calendar) := units (entries c) (mark c.due true)
theorem which (c i) : i ∈ overdue c ↔ Delay.openAt c i c.due=true ∧
    Delay.paused c i c.due=false := by
  rw [overdue,units_iff,Delay.Edge.state]
  simp [Moment.through_iff]

def profile (x : Page) :=
  let f := x.incident.file
  let c := x.calendar
  {x with calendar:=entries c,incident:={x.incident with file:=
    {f with breach:={f.breach with event:=mark c.due true}}}}

def triggered (x : Page) :=
  x.incident.file.breach.event==x.calendar.due && x.calendar.due.earlier x.asOf &&
  fits (profile x)

theorem period (x) (ok : triggered x=true) :
    x.incident.file.breach.debt=x.calendar.debt ∧ x.incident.file.breach.kind=.missing ∧
    x.incident.late=true ∧ x.incident.file.breach.event=x.calendar.due ∧
    x.calendar.due.earlier x.asOf=true ∧ x.incident.base=(overdue x.calendar).length ∧
    ∃ i, Delay.openAt x.calendar i x.calendar.due=true ∧ Delay.paused x.calendar i x.calendar.due=false := by
  simp only [triggered,Bool.and_eq_true,beq_iff_eq,fits_iff] at ok
  obtain ⟨⟨a,b⟩,c,d,e,k,n,_⟩ := ok
  have eq : x.incident.base=(overdue x.calendar).length := k
  refine ⟨c,d,e,a,b,eq,?_⟩
  have pos : (overdue x.calendar).length≠0 := eq ▸ (show x.incident.base≠0 from n)
  have member : ∃ i, i ∈ overdue x.calendar := by
    cases ls : overdue x.calendar with
    | nil => simp [ls] at pos
    | cons i is => exact ⟨i,List.mem_cons_self ..⟩
  obtain ⟨i,m⟩ := member
  exact ⟨i,(which ..).mp m⟩

def fixed (q : Ticket) :=
  let a := q.title.chosen.tariff
  decide (0<a.fine) && a.dailyBps==0 && a.totalCap.isNone

def options (x : Page) :=
  if triggered x then ((results x.view x.papers x.incident).filterMap (present x)).filter fixed
  else []

theorem offered (x q) : q ∈ options x ↔
    triggered x=true ∧ fixed q=true ∧ q.page=x ∧
    q.ground ∈ results x.view x.papers x.incident ∧
    eligible x q.ground=some q.title ∧ Covered q.title x.incident x.asOf := by
  cases a : triggered x with
  | false => simp [options,a]
  | true =>
    simp only [options,a,if_true,List.mem_filter,Forfeit.mapped,printed,true_and]
    constructor
    · rintro ⟨⟨r,p,w,l,k,i⟩,f⟩
      subst r
      exact ⟨f,w,p,k,i⟩
    · rintro ⟨f,w,p,k,i⟩
      exact ⟨⟨q.ground,p,w,rfl,k,i⟩,f⟩

inductive Decision where
  | owed (n : Nat) | excused | unresolved | conflict
  deriving DecidableEq, Repr

def classify (a : Evidence) (n : Nat) : Decision :=
  match a with
  | .yes => .owed n
  | .no => .excused
  | .unknown => .unresolved
  | .conflict => .conflict

def decideOne (x : Page) (q : Ticket) :=
  if q ∈ options x then
    some (classify (status .business .text q.title x.incident x.asOf) q.title.chosen.tariff.fine)
  else none

theorem duty (x q r) :
    decideOne x q=some r ↔ q ∈ options x ∧
      classify (Fault.liable (Fault.resolve .business .text x.incident.file x.asOf))
        q.title.chosen.tariff.fine=r := by
  by_cases m : q ∈ options x
  · obtain ⟨_,_,_,_,_,c⟩ := (offered ..).mp m
    simp [decideOne,m,status,(applies_iff ..).mpr c]
  · simp [decideOne,m]

theorem owed (x q n) : decideOne x q=some (.owed n) ↔ q ∈ options x ∧
    Fault.liable (Fault.resolve .business .text x.incident.file x.asOf)=.yes ∧
    q.title.chosen.tariff.fine=n := by
  rw [duty]
  cases Fault.liable (Fault.resolve .business .text x.incident.file x.asOf) <;> simp [classify]

theorem never (u v a p t) (no : Fault.liable (Fault.resolve u v p.file t)=.no) :
    status u v a p t=.no := by simp [status,no]

end Dogma.Forfeit.Law.File.Fine
