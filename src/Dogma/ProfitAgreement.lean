import Dogma.ProfitAssessment




set_option autoImplicit false
namespace Dogma.Injury.Preparation.Plant
open Production (Pact use)
abbrev Order := Production.Supply.File

def actions (p : Order) :=
  p.pact.filter fun d => p.equipment.any fun a => use p.job p.seen a d &&
    Production.accessible p.job p.seen [d] a

theorem actions_iff (p d) : d ∈ actions p ↔ d ∈ p.pact ∧
    ∃ a ∈ p.equipment, use p.job p.seen a d=true ∧
      Production.accessible p.job p.seen [d] a=true := by
  simp [actions,List.mem_filter,List.any_eq_true]

def record (p : Order) (d : Pact) (k : Key) : Action :=
  ⟨k,p.duty,.plant p.job,d.customer,.preparation,d.signed,d.known,.yes⟩

structure Link where
  id : Key
  deed : Pact
  deriving DecidableEq

def inspect (f : Case) (p : Order) (links : List Link) :=
  once (links.map Link.id) &&
    (links.all fun l => links.all fun m => decide (l.deed=m.deed → l.id=m.id)) &&
    (actions p).all (fun d => links.any fun l => decide (l.deed=d)) &&
    links.all fun l => decide (l.deed ∈ actions p) && decide (record p l.deed l.id ∈ active f)

def Related (f : Case) (p : Order) (links : List Link) :=
  Distinct (links.map Link.id) ∧
    (∀ l ∈ links, ∀ m ∈ links, l.deed=m.deed → l.id=m.id) ∧
    (∀ d ∈ actions p, ∃ l ∈ links, l.deed=d) ∧
    ∀ l ∈ links, l.deed ∈ actions p ∧ record p l.deed l.id ∈ active f

theorem inspect_iff (f p links) : inspect f p links=true ↔ Related f p links := by
  simp only [inspect,Related,once_iff,List.any_eq_true,List.all_eq_true,and_assoc,
    Bool.and_eq_true,decide_eq_true_eq]

def assess (f : Case) (p : Order) (links : List Link) :=
  if inspect f p links then evaluated f p else none

theorem assess_iff (f p ls ns cost) :
    assess f p ls=some (ns,cost) ↔ Related f p ls ∧ Reviewed f ∧
    p.duty=f.debt ∧ f.project=.plant p.job ∧ p.seen=f.cut ∧ p.due=f.untilTime ∧
    received f=ns ∧ Production.Supply.atDate p=cost := by
  simp [assess,Defects.if_result,inspect_iff,evaluated_iff]

theorem mustRead (f p ls ns cost d)
    (h : assess f p ls=some (ns,cost)) (m : d ∈ actions p) :
    ∃ l ∈ ls, l.deed=d ∧ ∃ n ∈ ns, n.action=record p d l.id ∧ n.reasons≠[] := by
  obtain ⟨⟨_,_,all,back⟩,r,_,_,_,_,rfl,_⟩ := (assess_iff ..).mp h
  obtain ⟨l,hl,rfl⟩ := all _ m
  have a := (active_iff ..).mp (back _ hl).2
  obtain ⟨n,hn,e⟩ := (considers f ((review_iff ..).mpr r) _).mpr a
  exact ⟨l,hl,rfl,n,hn,e,(r.2.2.2 n ((notes_iff ..).mp hn)).2.2⟩
end Dogma.Injury.Preparation.Plant
