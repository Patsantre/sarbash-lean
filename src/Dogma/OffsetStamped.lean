import Dogma.OffsetRefusal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Offset.Register.Audit



inductive Route where
  | ordinary
  | substitute (t : Foreign.Tender)
  | assignment (former : Person) (notified : Moment) (ready : Bool)
  deriving DecidableEq, Repr



structure Subject where
  active : Bond
  passive : Bond
  activeTerm : Term
  passiveTerm : Term
  deriving DecidableEq, Repr

def matter (f : Hearing.File) : Subject :=
  ⟨f.d.active.b,f.d.passive.b,f.d.active.term,f.d.passive.term⟩

structure Original where
  key : Key
  deal : Deal
  text : Statement
  sent : Moment
  route : Route
  subject : Subject
  deriving DecidableEq, Repr

def version (f : Hearing.File) : Original :=
  let n := f.d.notice
  ⟨n.uid,n.deal,n.what,n.time,match f.d.delegated with
    | none => .ordinary
    | some t => .substitute t,matter f⟩

namespace Mandate


def atCut (a : Moment) (t : Foreign.Tender) :=
  {t with frame:={t.frame with directions:=t.frame.directions.filter fun x => x.time.through a}}

def dated (a : Moment) (o : Original) : Original :=
  match o.route with
  | .substitute t => {o with route:=.substitute (atCut a t)}
  | _ => o


def expected (f : Hearing.File) :=
  if reciprocal f.d.active.b f.d.passive.b then {version f with route:=.ordinary}
  else dated f.d.notice.time (version f)

end Mandate

inductive Copies where
  | filed
  | compared (sheets : Key → Option Original)
  | grounded (sheets : Key → Option Original)

inductive Issue where
  | absent (paper : Key)
  | wrongText (paper : Key)
  | wrongTime (paper : Key)
  | wrongRoute (paper : Key)
  | recorded (p : Problem)
  deriving DecidableEq, Repr

def compare (id : Key) (o : Option Original) (f : Hearing.File) : Option Issue :=
  match o with
  | none => some (.absent id)
  | some u =>
    let a := version f
    if u.key≠a.key ∨ u.deal≠a.deal ∨ u.text≠a.text ∨ u.subject≠a.subject then some (.wrongText id)
    else if u.sent≠a.sent then some (.wrongTime id)
    else if u.route≠a.route then some (.wrongRoute id)
    else none

theorem faithful (id o f) : compare id o f=none ↔ o=some (version f) := by
  cases o with
  | none => simp [compare]
  | some a =>
    simp only [compare]
    generalize version f=b
    constructor
    · intro h
      split at h
      · contradiction
      rename_i eq
      simp at eq
      split at h
      · contradiction
      rename_i sv
      split at h
      · contradiction
      rename_i rt
      simp at sv rt
      obtain ⟨x,y,z,w⟩ := eq
      cases a;cases b
      simp at x y z w sv rt
      simp [x,y,z,w,sv,rt]
    intro h
    cases Option.some.inj h
    simp

def Mandate.examine (k : Key) (o : Option Original) (f : Hearing.File) : Option Issue :=
  match o with
  | none => some (.absent k)
  | some u =>
    let a := expected f
    if u.key≠a.key ∨ u.deal≠a.deal ∨ u.text≠a.text ∨ u.subject≠a.subject then some (.wrongText k)
    else if u.sent≠a.sent then some (.wrongTime k)
    else if (dated a.sent u).route≠a.route then some (.wrongRoute k)
    else none

def attached (m : Copies) (r : Registry) (e : Event) : Option Issue :=
  match m,e.what with
  | .compared g,.delivery k _ =>
    match r.copies k with
    | none => some (.recorded (.missingCopy k))
    | some c =>
      match r.acts c.act with
      | none => some (.recorded (.missingAct c.act))
      | some f => compare k (g k) f
  | .grounded g,.delivery k _ =>
    match r.copies k with
    | none => some (.recorded (.missingCopy k))
    | some c =>
      match r.acts c.act with
      | none => some (.recorded (.missingAct c.act))
      | some f => Mandate.examine k (g k) f
  | _,_ => none

theorem attachment (r : Registry) (e : Event) (k who g)
    (type : e.what=.delivery k who) :
    attached (.compared g) r e=none ↔
    ∃ c f, r.copies k=some c ∧ r.acts c.act=some f ∧ g k=some (version f) := by
  cases s : r.copies k with
  | none => simp [attached,s,type]
  | some c =>
    cases h : r.acts c.act with
    | none => simp [attached,s,type,h]
    | some f => simp [attached,s,type,h,faithful]

def explain (r : Registry) (p : Policy) (s : Ledger) (e : Event) (d : Change) : Option Refusal :=
  match e.what,d with
  | .delivery k _,.stop _ => do
    let c ← r.copies k
    let f ← r.acts c.act
    refusal p s e c f
  | _,_ => none

theorem reasons (r p s e i) (ok : decideRow r p s e=.ok (.stop i)) :
    ∃ k who c f w, e.what=.delivery k who ∧ r.copies k=some c ∧
      r.acts c.act=some f ∧ i=c.act ∧ Served p s e c who f ∧
      Basis p s e c f w ∧ explain r p s e (.stop i)=some w := by
  have h := ((okRow ..).mp ok).1
  cases u : e.what with
  | payment a =>
    simp only [inspect,u,cash_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,q⟩ := h
    contradiction
  | delivery k who =>
    simp only [inspect,u,delivered_iff] at h
    obtain ⟨c,f,x,y,_,_,z⟩ := h
    obtain ⟨id,served,w,q⟩ := (whyStop ..).mp z
    refine ⟨k,who,c,f,w,rfl,x,y,id,served,q,?_⟩
    simp [explain,u,x,y,refusal_iff,q]

structure Line where
  event : Key
  action : Change
  because : Option Refusal
  deriving Repr, DecidableEq

def row (m : Copies) (r : Registry) (p : Policy) (s : Ledger) (e : Event) :
    Except Issue Line :=
  match attached m r e with
  | some issue => .error issue
  | none =>
    match decideRow r p s e with
    | .error h => .error (.recorded h)
    | .ok d => .ok ⟨e.uid,d,explain r p s e d⟩

theorem row_iff (m r p s e l) :
    row m r p s e=.ok l ↔ attached m r e=none ∧
      decideRow r p s e=.ok l.action ∧ e.uid=l.event ∧ explain r p s e l.action=l.because := by
  cases l
  cases a : attached m r e <;> cases b : decideRow r p s e <;>
    simp [row,a,b] <;> constructor <;>
    rintro ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

end Dogma.Offset.Register.Audit
