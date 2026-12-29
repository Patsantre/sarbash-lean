import Dogma.LawfulMeasureTests
set_option autoImplicit false
namespace Dogma.Redress.ExchangeFile.Recovery

theorem orderOfActs (u a f x v q t b r m reverse)
    (h : bothWays u a f x v q t=some ((b,r,m),reverse)) :
    a.due.earlier f.breach.event=true ∧ f.breach.event.through v.declaration.time=true := by
  obtain ⟨time,_,_,_,given,_⟩ := (relation ..).mp h
  exact ⟨((claim ..).mp given).1.2.2.2.1,time⟩

namespace Examples
def atEvent (d : Moment) :=
  bothWays .both paid {file .yes with breach:={first with event:=d}}
    {x with atTime:=d} (letter .suspend) (against .suspend) (atPos 6)

theorem atNotice :
    atEvent ⟨1,9⟩=none ∧
    atEvent (atPos 0)=some ((claim10,⟨7,3,0⟩,true),none) ∧
    atEvent (atPos 1)=some ((claim10,⟨7,3,0⟩,true),none) ∧
    atEvent (atPos 2)=none := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Redress.ExchangeFile.Recovery
