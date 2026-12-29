import Dogma.LastTrials
set_option autoImplicit false
namespace Dogma.Destination.Last

theorem allSteps (r p es s d z) :
    cautious r p es s d=z ↔
      let u := {r with subgroupClock:=true}
      PathOf u d es.length p es (select u p es s d) z := whole_report ..

theorem ends (r p es s d) : (cautious r p es s d).unresolved=some .noProgress ↔ es=[] :=
  Length.reportNoProgressIffEmpty ..

theorem origin (es : List Entry) (h : clock es=.mixed) :
    ∃ x ∈ es, x.due=none := by
  apply Classical.byContradiction
  intro bad
  have all : clock es=.terms := by
    rw [terms_iff]
    intro x m
    cases k : x.due with
    | none => exact (bad ⟨x,m,k⟩).elim
    | some n => exact ⟨n,rfl⟩
  rw [all] at h
  contradiction



theorem noFutureSubgroup (p : Payment) (es : List Entry) (mixed : clock es=.mixed)
    (created : ∀ x ∈ es, x.born≤p.whenPaid.day) (term : clock (earliest es)=.terms) :
    samePast p (earliest es)=true := by
  obtain ⟨x,atX,none⟩ := origin es mixed
  have nonempty : es≠[] := by intro empty;rw [empty] at atX;cases atX
  obtain ⟨y,atY⟩ := minimum es nonempty
  obtain ⟨d,h⟩ := (terms_iff ..).mp term y atY
  have ⟨my,small⟩ := (earliest_iff ..).mp atY
  have eq : date y=d := by simp [date,h]
  have last : date x≤p.whenPaid.day := by simpa [date,none] using created x atX
  rw [past_iff _ _ (by intro bad;rw [bad] at atY;cases atY)]
  refine ⟨d,eq ▸ Nat.le_trans (small x atX) last,?_⟩
  intro z atZ
  obtain ⟨n,k⟩ := (terms_iff ..).mp term z atZ
  obtain ⟨mz,ch⟩ := (earliest_iff ..).mp atZ
  have same := Nat.le_antisymm (ch y my) (small z mz)
  simpa [date,k,h] using congrArg some same

theorem early (r p n es a ys) (h : byDate r p n es=.target a ys)
    (mixed : clock es=.mixed) (created : ∀ x ∈ es, x.born≤p.whenPaid.day)
    (term : clock ys=.terms) : samePast p ys=true := by
  rw [((byDate_iff ..).mp h).1] at term ⊢
  exact noFutureSubgroup _ _ mixed created term

namespace Trials
def runAt (x : Option Nat) (choice : Bool) (lawful : Bool) :=
  let es := debt 6 100 1 (some 6)::group x
  let r := {conditions with recycle:=true,subgroupClock:=choice,birthTie:=lawful}
  report r (paid 190) es (named 6) usual

def moveAgain (x : Option Nat) (lawful : Bool) :=
  let es := debt 6 100 1 (some 6)::debt 5 20 0 (some 0)::group x
  cautious {conditions with recycle:=true,birthTie:=lawful} (paid 210) es (named 6) usual

theorem checkedTwice :
    amounts (runAt none false false)=(0,0,0,90,some .equalWithoutTerm) ∧
    amounts (runAt (some 12) false false)=(30,60,0,0,none) ∧
    credited (runAt (some 12) true false).rows 6=100 ∧
    amounts (runAt none true false)=(0,0,0,90,some .equalWithoutTerm) ∧
    amounts (runAt (some 12) true false)=(0,0,0,90,some .equalWithoutTerm) ∧
    amounts (runAt (some 12) true true)=(30,60,0,0,none) ∧
    (runAt (some 12) true true).reasons=[.appointed,.equalBirth] ∧
    amounts (moveAgain (some 12) false)=(0,0,0,90,some .equalWithoutTerm) ∧
    amounts (moveAgain none true)=(30,60,0,0,none) ∧
    (moveAgain (some 12) true).reasons=[.appointed,.alignedCalendar,.equalBirth] ∧
    amounts (cautious {extended with recheckSole:=true} (paid 140) pair (named 7) law)=
      (100,0,0,40,some .law) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Destination.Last
