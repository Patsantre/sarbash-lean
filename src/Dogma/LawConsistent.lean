import Dogma.ForfeitLawTrials
import Dogma.OverlapTests
set_option autoImplicit false
namespace Dogma.Forfeit.Law
open Writing (Reading Offer)

theorem admits (v : Reading) (m : Statute) (z : Option Obligations.Penalty.Tariff)
    (ok : m.higher≠.conflict) : statutory v m z ≠ [] := by
  cases z with
  | none => simp [statutory]
  | some t =>
    cases h : m.higher <;> cases g : t.boundedBy m.minimum <;>
      simp_all [statutory,Evidence.options,Evidence.allows]

theorem defined (v : Reading) (s : Option Statute) (a : Option Offer)
    (b : Bond) (g : Trigger) (p : Evidence)
    (ok : authority s≠.conflict) : decideCase v s a b g p≠[] := by
  let r := (a.map (fun w => terms v (project w b g) b g p)).getD Ruling.absent
  cases s with
  | none => simp [decideCase,Option.filter]
  | some m =>
    change m.higher≠.conflict at ok
    cases e : enact m b g <;> simp [decideCase,Option.filter,e]
    change (match r with
            | .chosen z => statutory v m (some z.tariff)
            | .documents => [unresolvedForm v m a]
            | _ => statutory v m none) ≠ []
    cases r <;> first | apply admits v m _ ok | simp

theorem exists_iff (v s a d p) : decideDay v s a d p≠[] ↔ compatible s a p=true := by
  cases k : compatible s a p
  · simp [decideDay,k]
  · have e : authority s≠.conflict := by
      simp [compatible] at k
      exact k.1
    cases h : observed d.late d.file.breach.kind <;>
      simp [decideDay,k,h,defined v s a d.file.breach.debt _ p e]

theorem nonempty (v s a d p) : decideDay v s a d p≠[] ↔
    ∃ h w, (authority s).allows h=true ∧ (writingAt a p).allows w=true := by
  rw [exists_iff,compatible_iff]
end Dogma.Forfeit.Law

namespace Dogma.Overdue.Overlap
open Injury.Selection (Event Lock)

theorem onlyPenalty (t : Event) (f : Fine) :
    choices t .book none (some f)=[.penalty] ↔
    f.event=t ∧ f.effective=.yes ∧ ∃ k, f.source=.clause k := by
  by_cases h : f.event=t
  · cases s : f.source <;> cases g : f.effective <;>
      simp [choices,h,s,g,Evidence.options,Evidence.allows,applyRule,change,ordinary]
  · simp [choices,h]

theorem applicable (t : Event) (v : Lock) (cut seen : Moment) (xs : List (Item Plea)) (f : Fine) :
    plans t v cut seen xs none (some f)=[.penalty] ↔
      Trace.Admissible xs ∧ t.stamp.through cut=true ∧ cut.through seen=true ∧
      f.event=t ∧ f.effective=.yes ∧ ∃ k, f.source=.clause k := by
  rw [←onlyPenalty,←Trace.ordered_iff]
  have q : (choices t .book none (some f)).bind (select t v cut seen xs) =
      choices t .book none (some f) := by
    by_cases h : f.event=t
    · cases s : f.source <;> cases g : f.effective <;>
        simp [choices,h,s,g,Evidence.options,Evidence.allows,applyRule,change,ordinary,select]
    · simp [choices,h,select]
  unfold plans
  rw [q]
  split <;> simp_all [and_assoc]

namespace Trials
theorem distinguish :
    rule fine .book=[.penalty] ∧ rule {fine with effective:=.no} .book=[.interest] ∧
    rule {fine with effective:=.unknown} .book=[.interest,.penalty] ∧
    rule {fine with effective:=.conflict} .book=[] ∧
    rule fine .book (some (condition .add))=[.both] ∧
    rule {fine with source:=.law 31} .book=[.openIssue] ∧
    plans t .request cut cut [filed,filed] none (some fine)=[] ∧
    plans t .request cut cut [] none (some fine)=[.penalty] := by decide
end Trials
end Dogma.Overdue.Overlap
