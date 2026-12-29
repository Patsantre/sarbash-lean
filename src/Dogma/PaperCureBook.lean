import Dogma.PaperCureTests



set_option autoImplicit false
namespace Dogma.Personal.PaperCure.Book
open LaterPapers

def keys (x : Input) (ds : List Docket) :=
  x.b.payment.paid.delivery.uid ::
    ((x.events.filter fun e => e.act.time.through x.b.cut).map fun e => e.act.uid) ++
    ds.bind fun d => EventKeys.opt d.request ++ EventKeys.opt d.decision

def audit (x : Input) (ds : List Docket) (k : Reading) :=
  if EventKeys.distinct (keys x ds) && ds.all (fun d => (award x d k).isSome) then
    register x ds k
  else none

def Admissible (x : Input) (ds : List Docket) (k : Reading) :=
  EventKeys.Unique (keys x ds) ∧ (∀ d ∈ ds,∃ n, JudicialRecord x d k n) ∧
    EventKeys.Unique (ds.map Docket.loss)

theorem criterion (x ds k rows) : audit x ds k=some rows ↔
    Admissible x ds k ∧ rows=ds.map (fun d => (d.loss,award x d k)) := by
  have a (d) : (award x d k).isSome=true ↔ ∃ n, JudicialRecord x d k n := by
    simp only [←award_iff]
    cases award x d k <;> simp
  unfold audit Admissible
  split <;> rename_i h <;> simp only [Bool.and_eq_true,List.all_eq_true,EventKeys.distinct_iff,a] at h
  · rw [register_iff]
    exact ⟨fun ⟨u,r⟩ => ⟨⟨h.1,h.2,u⟩,r⟩,fun g => ⟨g.1.2.2,g.2⟩⟩
  · exact iff_of_false (by simp) (fun j => h ⟨j.1.1,j.1.2.1⟩)

theorem ceiling {x ds k rows i n} (ok : audit x ds k=some rows)
    (a : (i,some (some n)) ∈ rows) (p : 0<n) :
    ∃ d ∈ ds,d.loss=i ∧ d.expense.related=.yes ∧ d.expense.covered+n≤d.expense.gross := by
  rw [((criterion ..).mp ok).2] at a
  obtain ⟨d,m,h⟩ := List.mem_map.mp a
  exact ⟨d,m,(Prod.mk.inj h).1,limits _ _ _ _ (((granted_iff _ _ _ _ p).mp (Prod.mk.inj h).2).1)⟩

namespace Trials
open Tests
def repeatAct := {decided 4 with decision:=some {judgment 4 with uid:=42}}
def again := {decided 4 with loss:=72,request:=some {motion 4 with what:={(motion 4).what with loss:=72}}}
def books (ds : List Docket) := audit delayedPair ds history

theorem rule :
    heard repeatAct=some (some 4) ∧ books [repeatAct]=none ∧
    heard again=some (some 4) ∧ books [decided 4,again]=none ∧
    books [demand 4]=some [(71,some none)] ∧
    books [decided 0]=some [(71,some (some 0))] ∧
    books [decided 4]=some [(71,some (some 4))] ∧
    books [decided 5]=none ∧ books [openLink]=none ∧
    filed delayedPair openLink=some (some 4) ∧
    books [decided 4,decided 2]=none ∧
    books [{demand 4 with decision:=some {judgment 4 with uid:=5}}]=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Personal.PaperCure.Book
