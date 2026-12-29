import Dogma.Quality
set_option autoImplicit false
namespace Dogma.Standard



def consistent (xs : List Rule) :=
  let rs := program xs
  rs.all fun r => rs.all fun s => decide (r.source=s.source → r.n=s.n)

theorem agreement (xs) : consistent xs=true ↔
    ∀ r, Governs xs r → ∀ s, Governs xs s → r.source=s.source → r.n=s.n := by
  simp only [consistent,List.all_eq_true,select_iff,decide_eq_true_eq]

def byKind (xs : List Rule) (n : Nat) :=
  if consistent xs then response .alternative xs n else Evidence.conflict

theorem kinds (xs n) : byKind xs n=.yes ↔
    Allowed .alternative xs n ∧
    ∀ r, Governs xs r → ∀ s, Governs xs s → r.source=s.source → r.n=s.n := by
  rw [←agreement,←correct_iff]
  cases h : consistent xs <;> simp [byKind,h]

theorem clash (xs) (r s : Rule) (p : Governs xs r) (q : Governs xs s)
    (k : r.source=s.source) (u : r.n≠s.n) : ∀ n, byKind xs n=.conflict := by
  have fail : ¬consistent xs=true := fun e => u ((agreement ..).mp e r p s q k)
  intro n
  exact if_neg fail

def customs := [Rule.mk .custom 8,Rule.mk .custom 9]
theorem contrary :
    response .alternative customs 8=.yes ∧ response .alternative customs 9=.yes ∧
    byKind customs 8=.conflict ∧ byKind customs 9=.conflict ∧
    byKind [⟨.ordinary,9⟩,⟨.ordinary,8⟩] 9=.conflict ∧
    byKind contrast 8=.yes ∧ byKind contrast 9=.yes ∧
    response .together contrast 8=.conflict ∧
    byKind (⟨.law,7⟩::customs) 7=.yes ∧ byKind (⟨.law,7⟩::customs) 9=.no ∧
    byKind [⟨.law,7⟩,⟨.term,9⟩] 7=.conflict ∧
    byKind [⟨.custom,8⟩,⟨.custom,8⟩] 8=.yes ∧ byKind [] 8=.unknown := by decide
end Dogma.Standard
namespace Dogma.Quality
open Standard

def inspectKind (o : Order) (e : Event) :=
  {inspect .alternative o e with place:=byKind o.atPlace e.place}

theorem cumulativeExamination (o e) : (inspectKind o e).finished=true ↔
    (Exact .alternative o e ∧ e.received=true) ∧ consistent o.atPlace=true := by
  rw [←complete_iff]
  cases h : consistent o.atPlace <;> simp [inspectKind,Report.finished,Report.conforms,inspect,byKind,h]

theorem twoCustoms :
    let o := {goods with atPlace:=customs}
    let e := {truck 2 true with place:=8}
    (inspect .alternative o e).finished=true ∧
    (inspectKind o e).place=.conflict ∧ (inspectKind o e).finished=false ∧
    (inspectKind {o with atPlace:=contrast} e).finished=true := by decide
end Dogma.Quality
