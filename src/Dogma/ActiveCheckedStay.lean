import Dogma.ActiveRelationStay



set_option autoImplicit false
namespace Dogma.Plural.Active.Relation.Checked
open Balance

inductive PriorityOf where
  | lasting | replaced | unknown
  deriving Repr, DecidableEq

def frame (v : PriorityOf) (a : FileAt) (p : Promise) : Option FileAt :=
  match a.accelerated with
  | none => some a
  | some d =>
    if d=p.given then none else
    if d.earlier p.given then
      match v with
      | .lasting => some a
      | .replaced => some {a with accelerated:=none}
      | .unknown => none
    else some a

theorem frames (v a p x) : frame v a p=some x ↔
    (a.accelerated=none ∧ x=a) ∨
    (∃ d,a.accelerated=some d ∧
      ((p.given.earlier d=true ∧ x=a) ∨
        (d.earlier p.given=true ∧
          ((v=.lasting ∧ x=a) ∨ (v=.replaced ∧ x={a with accelerated:=none}))))) := by
  cases h : a.accelerated with
  | none => simp [frame,h] <;> first | exact eq_comm | rfl
  | some d =>
    have sep : d.earlier p.given=true → p.given.earlier d=false := by
      simp [Moment.earlier];omega
    rcases Moment.total d p.given with b|b|b
    · have k : d≠p.given := by intro q; simp [q,Moment.earlier] at b
      cases v <;> simp [frame,h,b,sep b,k] <;> first | exact eq_comm | rfl
    · simp [frame,h,b,Moment.earlier]
    · have k : d≠p.given := by intro q; simp [q,Moment.earlier] at b
      have j : d.earlier p.given=false := Bool.eq_false_iff.mpr (fun y => by simp [sep y] at b)
      simp [frame,h,b,j,k] <;> first | exact eq_comm | rfl

def connected (a : FileAt) (e : Letter) (r : Objection Promise) (t : Tape) (c : Moment) :=
  let g := r.what.relation
  relevant a e r c && g.complete==.yes && g.content.binding==.yes &&
  g.content.given.earlier g.content.endAt && g.content.given.earlier r.time &&
  a.extensions.isEmpty && decide (e∈t.demands) &&
  Many.distinct (r.uid::(t.demands.map Item.uid ++ t.handovers.map Item.uid)) &&
  Many.distinct (r.time::(t.demands.map Item.time ++ t.handovers.map Item.time))

def CheckedEntry (a : FileAt) (e : Letter) (r : Objection Promise) (t : Tape) (c : Moment) :=
  let g := r.what.relation
  relevant a e r c=true ∧ g.complete=.yes ∧ g.content.binding=.yes ∧
  g.content.given.earlier g.content.endAt=true ∧ g.content.given.earlier r.time=true ∧
  a.extensions=[] ∧ e∈t.demands ∧
  Many.Distinct (r.uid::(t.demands.map Item.uid ++ t.handovers.map Item.uid)) ∧
  Many.Distinct (r.time::(t.demands.map Item.time ++ t.handovers.map Item.time))

theorem connected_iff (a e r t c) :
    connected a e r t c=true ↔ CheckedEntry a e r t c := by
  have j (xs : List Stay) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  simp [connected,CheckedEntry,Many.distinct_iff,j,and_assoc]

def reconsider (v : PriorityOf) (u : Effect) (w : Priority) (a : FileAt) (e : Letter)
    (r : Objection Promise) (t : Tape) (c : Moment) : Option (Finding × Answer) := do
  if !connected a e r t c then none else
  let b ← frame v a r.what.relation.content
  let j ← weigh excused b e r c
  let y ← check u w (addStay b r.what.relation) t c e.what.creditor
  some (j,y)

theorem related (v u w a e r t c j y) : reconsider v u w a e r t c=some (j,y) ↔
    CheckedEntry a e r t c ∧ ∃ b,frame v a r.what.relation.content=some b ∧
    weigh excused b e r c=some j ∧
    check u w (addStay b r.what.relation) t c e.what.creditor=some y := by
  cases q : connected a e r t c <;>
    simp [reconsider,q,←connected_iff,bind,Option.bind_eq_some,and_assoc]

theorem blocks {v u w a e r t c j y}
    (h : reconsider v u w a e r t c=some (j,y)) :
    r.what.relation.duty=a.debt.file ∧ e∈t.demands ∧ r.uid∉t.handovers.map Item.uid ∧
    r.time∉t.handovers.map Item.time := by
  obtain ⟨⟨g,_,_,_,_,_,m,i,d⟩,_⟩ := (related ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,b,_⟩ := (details ..).mp g
  cases i with
  | cons hi _ =>
    cases d with
    | cons hd _ =>
      exact ⟨b,m,fun q => hi (List.mem_append_of_mem_right _ q),
        fun q => hd (List.mem_append_of_mem_right _ q)⟩
end Dogma.Plural.Active.Relation.Checked
