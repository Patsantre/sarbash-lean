import Dogma.ProfitAgreement




set_option autoImplicit false
namespace Dogma.Injury.Preparation.Shift
open Production (Pact Asset Slot accessible use)
open Plant (Order Link record)

def windows (z : Slot) : List Moment → List Slot
  | [] => [z]
  | t::ts => {z with stop:=t} :: windows {z with start:=t} ts

theorem chain_iff (s xs ys z ts) :
    Production.Plan.Covers s xs ys z ts ↔
      ∀ w ∈ windows z ts, ∃ a ∈ ys, accessible w s xs a=true := by
  rw [← Production.Plan.covered]
  induction ts generalizing z with
  | nil => simp [windows,Production.Plan.run,Production.capable,List.any_eq_true]
  | cons t ts ih =>
    simp only [Production.Plan.run,Bool.and_eq_true,ih,windows,
      List.forall_mem_cons,Production.capable,List.any_eq_true]

def fitsPart (p : Order) (w : Slot) (d : Pact) :=
  p.equipment.any fun a => use w p.seen a d && accessible w p.seen [d] a

def deeds (p : Order) :=
  p.pact.filter fun d => (windows p.job p.switches).any fun w => fitsPart p w d

def Supports (p : Order) (d : Pact) :=
  d ∈ p.pact ∧ ∃ w ∈ windows p.job p.switches, ∃ a ∈ p.equipment,
    use w p.seen a d=true ∧ accessible w p.seen [d] a=true

theorem deeds_iff (p d) : d ∈ deeds p ↔ Supports p d := by
  simp only [deeds,Supports,List.mem_filter,List.any_eq_true,fitsPart,Bool.and_eq_true]

theorem original (p : Order) (one : p.switches=[]) : deeds p=Plant.actions p := by
  simp [deeds,Plant.actions,windows,one,fitsPart]

structure Finding where
  deed : Pact
  note : Note
  deriving DecidableEq



def inspect (f : Case) (p : Order) (ls : List Link) (fs : List Finding) :=
  once (ls.map Link.id) && once (fs.map (fun u => u.note.action.uid)) &&
    (ls.all fun l => ls.all fun m => decide (l.deed=m.deed → l.id=m.id)) &&
    ((deeds p).all fun d => ls.any fun l => decide (l.deed=d)) &&
    (ls.all fun l => decide (l.deed ∈ deeds p) && fs.any fun a =>
      decide (a.deed=l.deed ∧ a.note.action=record p l.deed l.id)) &&
    fs.all fun a => decide (a.note ∈ received f) &&
        ls.any fun l => decide (a.deed=l.deed ∧ a.note.action=record p l.deed l.id)

def Linked (f : Case) (p : Order) (ls : List Link) (fs : List Finding) :=
  Distinct (ls.map Link.id) ∧ Distinct (fs.map (fun u => u.note.action.uid)) ∧
    (∀ l ∈ ls, ∀ m ∈ ls, l.deed=m.deed → l.id=m.id) ∧
    (∀ d, Supports p d → ∃ l ∈ ls,l.deed=d) ∧
    (∀ l ∈ ls, Supports p l.deed ∧ ∃ a ∈ fs,
      a.deed=l.deed ∧ a.note.action=record p l.deed l.id) ∧
    ∀ a ∈ fs, a.note ∈ received f ∧ ∃ l ∈ ls,
      a.deed=l.deed ∧ a.note.action=record p l.deed l.id

theorem inspect_iff (f p ls fs) : inspect f p ls fs=true ↔ Linked f p ls fs := by
  simp only [inspect,Linked,once_iff,List.any_eq_true,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,and_assoc,← deeds_iff]
end Dogma.Injury.Preparation.Shift
