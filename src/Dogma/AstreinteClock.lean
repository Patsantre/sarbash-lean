import Dogma.AstreinteActTests
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act

theorem calendar (p c x n) : test p c x n=.badTerm ↔
    0<n ∧ x.case.date.through ⟨x.case.start,0⟩=false := by
  unfold test
  split
  · simp_all
  · next g =>
    split
    · simp [g]
    · split <;> simp [g]

def point (x : File) (n : Nat) := if n=0 then x.case.date else Moment.mk x.case.start 0
def empty (x : File) (n : Nat) : Record := ⟨x,n,some (point x n),none,none⟩

theorem witness (p c x n)
    (b : x.case.suit.completed=none) (d : x.case.suit.closed=none)
    (h : tangible x.case.suit.obligation.object=true) :
    test p c x n=.eligible true ↔
      observe p c (empty x n) (point x n)=some (true,true,none,0) := by
  rw [yes,record]
  constructor
  · intro g
    have k : n=0 ∨ x.case.date.through ⟨x.case.start,0⟩=true := by
      rcases g.2 with a | ⟨_,a,_⟩
      · exact .inl a
      · exact .inr a.2.2.2
    have z : Proper p c (empty x n) (point x n) := by
      simp only [Proper,empty,start,g,b,d,h,k]
      by_cases u : n=0
      · simp [point,u,Moment.through]
      · have a := k.resolve_left u
        simp [point,u,a]
        simp [Moment.through]
    refine ⟨z,?_,?_,?_,?_⟩
    · simp [finalAt,empty,Option.any,Moment.through]
    · simp [openAt,receiptAt,empty,finalAt,Option.any,Moment.through,Option.filter]
    · rfl
    · rw [←owed,due]
      by_cases u : n=0
      · simp [empty,u]
      · cases a : x.case.scale <;> simp [periods,endTime,start,empty,Option.any,finalAt,
          Option.filter,Moment.through,Moment.earlier,a,point,u]
  · exact fun y => y.1.1

theorem consistency (p c x n) (b : x.case.suit.completed=none) (d : x.case.suit.closed=none)
    (h : tangible x.case.suit.obligation.object=true) :
    test p c x n=.eligible true ↔ ∃ effective delivered grace t,
      usable p c ⟨x,n,effective,delivered,grace⟩ t=true := by
  constructor
  · intro y
    have u := (witness p c x n b d h).mp y
    exact ⟨_,_,_,_,(coherent ..).mpr ((record ..).mp u).1⟩
  · rintro ⟨_,_,_,_,u⟩
    exact (yes ..).mpr ((coherent ..).mp u).1

namespace Tests
open Trials (reading)
open Choice.Tests (file ruling)
def onDay (pos date : Nat) : File :=
  ⟨{ruling with date:=⟨8,pos⟩,start:=date},{file.gain with start:=date},fun _ _ => ⟨true,true,true⟩⟩

def amount (pos date : Nat) :=
  observe reading .principles (empty (onDay pos date) 19) ⟨10,0⟩

theorem precision :
    authorized reading .principles (candidate (onDay 1 8) 19)=true ∧
    test reading .principles (onDay 1 8) 19=.badTerm ∧
    amount 1 8=none ∧
    test reading .principles (onDay 0 8) 19=.eligible true ∧
    amount 0 8=some (true,true,none,38) ∧
    test reading .principles (onDay 1 9) 19=.eligible true ∧
    amount 1 9=some (true,true,none,19) ∧
    test reading .exceeds (onDay 1 9) 19=.eligible true := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Nature.Choice.Act
