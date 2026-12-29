import Dogma.ActiveSingle
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.Active
open JointDuty

theorem oneLetter (v : Priority) (a : FileAt) (d : Person) (t : Moment) (e : Letter) :
    target v a d t [e]=.only e.what.creditor ↔ live a d t e=true := by
  have w : e.time.earlier e.time=false := by simp [Moment.earlier]
  cases k : live a d t e <;>
    simp [target,free,k,candidates,selected,blocks,w,resolve]

theorem wholeLetter (v a d t e) :
    target v a d t [e]=.only e.what.creditor ↔
      e.what.key=a.debt.file.key ∧ e.deal=a.debt.file.deal ∧ d=e.what.debtor ∧
      (∃ q,active a.debt=true ∧ d∈a.debt.file.group.payers.ids ∧
        e.what.creditor∈a.debt.file.group.holders.ids ∧
        Quota a.debt.file .payers (reasonsFor a.debt .payers) a.debt.terms d q ∧ 0<q.total) ∧
      a.due.through e.time=true ∧ e.time.earlier t=true ∧
      late a d e.what.creditor e.time=false := by
  simp only [oneLetter,live_iff,assigned,and_assoc]

theorem everyFraction (b d k q)
    (solid : active b=true) (part : external b.file d k=true)
    (several_ : determined b.file .payers (reasonsFor b .payers)=false)
    (equal : Plural.terms .externalBasis b.file .payers b.terms=none) :
    exactCeiling b d k=some q ↔
      q=Ratio.mk b.file.face b.file.group.payers.ids.length := by
  have p := (determined_iff ..).mp solid |>.1
  simp [exactCeiling,solid,part,equalPart _ _ _ _ _ _ several_ equal,defaultPart,
    (frame_iff _).mpr p,File.side,(Parties.member_iff ..).mpr ((endpoints ..).mp part).1,eq_comm]

namespace Fractions
open Trials
def book (n : Nat) : FileAt := {base with debt:={several with file:={bothSides with face:=n}}}
def next (d : Person) : Letter := {ask20 2 with what:=⟨7,20,d⟩}
def answer (n : Nat) (p : Person := 10) (v := Priority.all) :=
  target v (book n) p ⟨10,3⟩ [next p]
def named (entries : Table) (s := Scope.law) : Debt :=
  {(book 5).debt with terms:=some ⟨7,17,.payers,entries,s,true⟩}
def three := {(book 1).debt with file:=money ⟨⟨10,[11,12]⟩,⟨20,[21]⟩,.another⟩ 1}

theorem boundary :
    ceiling (book 5).debt 10 20=none ∧ exactCeiling (book 5).debt 10 20=some ⟨5,2⟩ ∧
    exactCeiling (book 5).debt 11 21=some ⟨5,2⟩ ∧
    ceiling (book 6).debt 11 21=some 3 ∧ exactCeiling (book 6).debt 11 21=some ⟨6,2⟩ ∧
    answer 4=.only 20 ∧ answer 5=.only 20 ∧ answer 6=.only 20 ∧
    answer 5 11 .first=.only 20 ∧ answer 5 11 .all=.only 20 ∧
    exactCeiling three 12 21=some ⟨1,3⟩ ∧
    target .first {base with debt:=three} 12 ⟨10,3⟩ [next 12]=.only 20 ∧
    target .all (book 5) 10 ⟨10,2⟩ [next 10]=.choice ∧
    target .all (book 5) 11 ⟨10,3⟩ [next 10]=.choice ∧
    target .all {(book 5) with extensions:=[extension [20]]} 10 ⟨10,3⟩ [next 10]=.choice := by
  repeat' first | apply And.intro | rfl

theorem exceptions :
    exactCeiling (named [(11,4),(10,1)]) 10 21=some ⟨1,1⟩ ∧
    exactCeiling (named [(11,4),(10,1)]) 11 20=some ⟨4,1⟩ ∧
    exactCeiling (named [(11,4),(10,1)] .proceeds) 11 20=some ⟨5,2⟩ ∧
    exactCeiling (named [(11,3),(10,1)]) 11 20=none ∧
    exactCeiling (named [(11,3),(11,2)]) 11 20=none ∧
    exactCeiling (named [(11,4),(10,1)]) 12 20=none ∧
    exactCeiling campers 11 21=some ⟨1,1⟩ := by
  repeat' first | apply And.intro | rfl
end Fractions
end Dogma.Plural.Active
