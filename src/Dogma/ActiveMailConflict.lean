import Dogma.ActiveCompletionTests


set_option autoImplicit false
namespace Dogma.Plural.Active.Mail
theorem conflict (u w a c ps xs p) (h : p∈letters a c ps) (m : p.delivery=.conflict) :
    consider .receipt u w a c ps xs=none := by
  have k : sound .receipt a c p=false := by
    cases e : p.notice.what.received <;> simp [sound,established,e,m]
  have v : valid .receipt a c ps=false := by
    rw [Bool.eq_false_iff]
    intro good
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at good
    have ans := good.1 p h
    rw [k] at ans
    contradiction
  have part : partialFile .receipt a c ps=false := by
    rw [Bool.eq_false_iff]
    intro good
    simp only [partialFile,Bool.and_eq_true,List.all_eq_true] at good
    have ans := good.2 p h
    simp [k,m] at ans
  simp [consider,permits,part,v]

theorem presented (a c p) :
    sound .presentation a c p=true ↔ DemandTime.Directed (debtRoute a p) p.notice := by
  simp [qualified]

namespace Tests
def conflictNow := {receipt with delivery:=Evidence.conflict}
def conflictAfter := {missing with delivery:=Evidence.conflict}

theorem evidence :
    test [conflictNow]=none ∧
    test [conflictNow] .presentation=some ⟨100,[],100⟩ ∧
    test [conflictNow] .presentation=test [receipt] .presentation ∧
    test [ask 20 1 4 (some 3) .conflict] .presentation=none ∧
    lateMail conflictAfter=none ∧
    lateMail conflictAfter 100 [] .fixed .all .presentation=some ⟨0,[(21,100)],0⟩ ∧
    lateMail conflictAfter 100 [extra 17] .fixed .all .presentation=some ⟨0,[(21,100)],17⟩ := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Plural.Active.Mail
