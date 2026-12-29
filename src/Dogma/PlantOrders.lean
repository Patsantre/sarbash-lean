import Dogma.ShiftSupport







set_option autoImplicit false
namespace Dogma.Injury.Preparation.PlantOrders
open Production (Pact Slot)
open Production.Supply (visible good)

structure Paper where
  number : Key
  revision : Key
  terms : Pact
  deriving DecidableEq




structure Sheet where
  paper : Paper
  resource : Key
  uid : Key
  started : Option Moment
  fee : Nat
  crew : Option Action
  deriving DecidableEq

structure Notice where
  paper : Paper
  resource : Key
  claimed : Moment
  filed : Moment
  note : Note
  deriving DecidableEq

structure Book where
  order : Plant.Order
  file : Case
  sheets : List Sheet
  notices : List Notice

def entry (b : Book) (s : Sheet) := Plant.record b.order s.paper.terms s.uid




def consistent (s t : Sheet) : Prop :=
  (s.uid = t.uid → s = t) ∧
  (s.paper.number = t.paper.number → s.paper = t.paper ∧ s.resource = t.resource) ∧
  (s.resource = t.resource → s.started = t.started ∧ s.fee = t.fee ∧ s.crew = t.crew)

instance (s t : Sheet) : Decidable (consistent s t) := by
  unfold consistent
  infer_instance



def register (b : Book) :=
  decide (b.sheets.map (fun s => s.paper.terms) = b.order.pact) &&
  b.sheets.all fun s =>
    decide (s.paper.terms ∈ b.order.pact) && decide (entry b s ∈ b.file.actions) &&
    b.sheets.all fun t => decide (consistent s t)

def Registered (b : Book) :=
  b.sheets.map (fun s => s.paper.terms) = b.order.pact ∧
  ∀ s ∈ b.sheets, s.paper.terms ∈ b.order.pact ∧ entry b s ∈ b.file.actions ∧
    ∀ t ∈ b.sheets, consistent s t

theorem register_iff (b) : register b = true ↔ Registered b := by
  simp only [register, Registered, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

theorem listed (b : Book) (h : Registered b) (d) :
    d ∈ b.order.pact ↔ ∃ s ∈ b.sheets, s.paper.terms = d := by
  rw [← h.1, List.mem_map]

theorem copy (b : Book) (h : Registered b) (s t : Sheet)
    (l : s ∈ b.sheets) (r : t ∈ b.sheets) (eq : s.paper.number = t.paper.number) :
    s.paper = t.paper ∧ s.resource = t.resource ∧ s.started = t.started ∧ s.fee = t.fee ∧ s.crew = t.crew := by
  have k := (h.2 s l).2.2 t r
  obtain ⟨e,f⟩ := k.2.1 eq
  exact ⟨e,f,k.2.2 f⟩

def snapshot (b : Book) :=
  {b.order with delivery := visible b.order.seen b.order.delivery}

def rawMaterial (p : Plant.Order) : Bool :=
  match p.missing with
  | .material _ => true
  | .machine => false



def check (b : Book) :=
  let p := b.order
  rawMaterial p && good (snapshot b) &&
  decide (volume p.duty p.due (snapshot b).delivery = 0) &&
  p.tradeKnown.through p.seen && p.seen.through b.file.cut &&
  decide (p.duty = b.file.debt) && decide (b.file.project = .plant p.job) &&
  register b && review b.file

def Valid (b : Book) :=
  (∃ i, b.order.missing = .material i) ∧ good (snapshot b) = true ∧
  Received b.order.duty b.order.due (snapshot b).delivery 0 ∧
  b.order.tradeKnown.through b.order.seen = true ∧ b.order.seen.through b.file.cut = true ∧
  b.order.duty = b.file.debt ∧ b.file.project = .plant b.order.job ∧
  Registered b ∧ Reviewed b.file

theorem check_iff (b) : check b = true ↔ Valid b := by
  have raw : rawMaterial b.order = true ↔ ∃ i, b.order.missing = .material i := by
    unfold rawMaterial
    cases b.order.missing <;> simp
  simp only [check, Valid, Bool.and_eq_true, raw, decide_eq_true_eq, received_iff,
    register_iff, review_iff, and_assoc]



theorem considered (b : Book) (h : Valid b) (a : Action) :
    (∃ n ∈ received b.file, n.action = a ∧ n.reasons ≠ []) ↔
    Scope b.file a ∧ a.aimed = .yes := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := h
  rw [← considers b.file ((review_iff _).mpr r) a]
  constructor
  · rintro ⟨n,m,e,_⟩
    exact ⟨n,m,e⟩
  rintro ⟨n,m,e⟩
  exact ⟨n,m,e,(r.2.2.2 n ((notes_iff ..).mp m)).2.2⟩




def line (b : Book) (s : Sheet) (t : Moment) :=
  let p := b.order
  let ws := Shift.windows p.job p.switches
  (ws.all fun w => Production.capable w p.seen
    (if t.through w.start then [s.paper.terms] else []) p.equipment) &&
  ws.any fun w => t.through w.start && Shift.fitsPart p w s.paper.terms

def Line (b : Book) (s : Sheet) (t : Moment) :=
  let p := b.order
  (∀ w ∈ Shift.windows p.job p.switches, ∃ a ∈ p.equipment,
    Production.accessible w p.seen (if t.through w.start then [s.paper.terms] else []) a = true) ∧
  ∃ w ∈ Shift.windows p.job p.switches, t.through w.start = true ∧
    ∃ a ∈ p.equipment, Production.use w p.seen a s.paper.terms = true ∧
      Production.accessible w p.seen [s.paper.terms] a = true

theorem line_iff (b s t) : line b s t = true ↔ Line b s t := by
  simp only [line, Line, Production.capable, Shift.fitsPart, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true]




def Crew (b : Book) (s : Sheet) (t : Moment) : Prop :=
  match s.crew with
  | none => True
  | some a => a ∈ b.file.actions ∧ a.debt = b.file.debt ∧ a.project = b.file.project ∧
      a.person = b.file.debt.creditor ∧ a.kind = .measure ∧ a.aimed = .yes ∧
      a.uid ≠ s.uid ∧ a.occurred.through t = true

instance (b s t) : Decidable (Crew b s t) := by
  unfold Crew
  cases s.crew <;> infer_instance

def informed (s : Sheet) (k : Moment) :=
  match s.crew with
  | none => true
  | some a => a.known.through k



def reported (b : Book) (s : Sheet) (t : Moment) :=
  b.notices.any fun m => decide (m.paper = s.paper ∧ m.resource = s.resource ∧
    m.claimed = t ∧ m.note.action = entry b s ∧ m.filed.through b.file.cut = true)

theorem reported_iff (b s t) : reported b s t = true ↔
    ∃ m ∈ b.notices, m.paper = s.paper ∧ m.resource = s.resource ∧ m.claimed = t ∧
      m.note.action = entry b s ∧ m.filed.through b.file.cut = true := by
  simp only [reported,List.any_eq_true,decide_eq_true_eq]



def told (b : Book) (s : Sheet) (t : Moment) :=
  informed s b.file.cut && b.notices.any fun m => decide (m.paper = s.paper ∧ m.resource = s.resource ∧
    m.claimed = t ∧ m.note.action = entry b s ∧ m.note ∈ received b.file ∧
    t.through m.note.time = true ∧ m.note.time.through m.filed = true ∧
    m.filed.through b.file.cut = true ∧ m.note.effect = .supports)

def Told (b : Book) (s : Sheet) (t : Moment) :=
  informed s b.file.cut = true ∧ ∃ m ∈ b.notices, m.paper = s.paper ∧ m.resource = s.resource ∧ m.claimed = t ∧
    m.note.action = entry b s ∧ m.note ∈ b.file.notes ∧ m.note.time.through b.file.cut = true ∧
    t.through m.note.time = true ∧ m.note.time.through m.filed = true ∧
    m.filed.through b.file.cut = true ∧ m.note.effect = .supports

theorem told_iff (b s t) : told b s t = true ↔ Told b s t := by
  simp only [told, Told, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, notes_iff, and_assoc]

theorem message (b s t) (h : Told b s t) : reported b s t = true := by
  obtain ⟨_,m,k,p,r,c,a,_,_,_,_,f,_⟩ := h
  exact (reported_iff ..).mpr ⟨m,k,p,r,c,a,f⟩

inductive View where | actual | documented deriving DecidableEq

def enabled (b : Book) (v : View) (s : Sheet) :=
  match s.started with
  | none => false
  | some t =>
    decide (entry b s ∈ active b.file) && decide (s.paper.terms.partner ≠ b.order.job.customer) &&
    s.paper.terms.signed.through t && t.through b.file.untilTime && decide (Crew b s t) && line b s t &&
    (match v with | .actual => true | .documented => told b s t)

def Applied (b : Book) (s : Sheet) (t : Moment) :=
  s.started = some t ∧ Scope b.file (entry b s) ∧
  s.paper.terms.partner ≠ b.order.job.customer ∧ s.paper.terms.signed.through t = true ∧
  t.through b.file.untilTime = true ∧ Crew b s t ∧ Line b s t

theorem enabled_iff (b v s) : enabled b v s = true ↔
    ∃ t, Applied b s t ∧ (v = .documented → Told b s t) := by
  have aim : (entry b s).aimed = .yes := rfl
  cases v <;> cases e : s.started <;>
    simp [Applied, enabled, e, active_iff, aim, line_iff, told_iff, and_assoc]

theorem actualOnly (b s) :
    enabled b .actual s = true ∧ enabled b .documented s = false ↔
    ∃ t, Applied b s t ∧ ¬ Told b s t := by
  rw [← Bool.not_eq_true, enabled_iff, enabled_iff]
  simp
  constructor
  · rintro ⟨⟨t,h⟩,no⟩
    exact ⟨t,h,fun k => no t h k⟩
  rintro ⟨t,h,no⟩
  refine ⟨⟨t,h⟩,?_⟩
  intro u g m
  have e := Option.some.inj (g.1.symm.trans h.1)
  exact no (e ▸ m)

theorem supported (b : Book) (h : Valid b) (s : Sheet) (m : s ∈ b.sheets)
    (v) (k : enabled b v s = true) :
    Shift.Supports b.order s.paper.terms ∧
    ∃ n ∈ received b.file, n.action = entry b s ∧ n.reasons ≠ [] := by
  obtain ⟨_,_,_,_,_,_,_,r,_⟩ := id h
  obtain ⟨_,⟨_,sc,_,_,_,_,_,w,a,_,u,i,j,l⟩,_⟩ := (enabled_iff ..).mp k
  exact ⟨⟨(r.2 _ m).1,w,a,u,i,j,l⟩,(considered b h _).mpr ⟨sc,rfl⟩⟩

theorem crewRead (b s) (ok : Valid b) (useOK : enabled b .documented s = true)
    (a : Action) (assigned : s.crew = some a) :
    a.kind = .measure ∧ ∃ n ∈ received b.file, n.action = a ∧ n.reasons ≠ [] := by
  obtain ⟨t,⟨_,_,_,_,time,staff,_⟩,report⟩ := (enabled_iff ..).mp useOK
  have known := (report rfl).1
  simp only [Crew,informed,assigned] at staff known
  obtain ⟨m,d,p,c,k,y,_,occ⟩ := staff
  refine ⟨k,(considered b ok _).mpr ⟨⟨m,d,p,c,?_,known⟩,y⟩⟩
  simp only [Moment.through_iff] at time occ ⊢
  omega

end Dogma.Injury.Preparation.PlantOrders
