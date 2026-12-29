import Dogma.JoinedPayOrder
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset

private def priorRow (y : Conclusion) : Answer :=
  ⟨y.holder,sent (y.firstPart.entries.map Receipt.actual),taken y.firstPart.entries,
    y.firstPart.balance.openDebt,y.firstPart.balance.secured,y.setoff.available,
    y.setoff.used,y.setoff.rest.openDebt,y.setoff.reciprocal,y.setoff.rest.secured,
    y.written,0,y.preserved,y.ended,0⟩

private theorem priorResult (f : Events) (g : f.Admissible) (p : Plan) :
    priorRow (result ⟨f,[]⟩ p)=f.calculateUnchecked p := by
  have k := original f g
  unfold Events.calculateUnchecked
  rw [f.residual_face.2.1,(f.finish g p).1,f.anotherSide g p]
  simp only [priorRow,result,early,late,List.filter,applyAll,List.map,sent,taken,
      k.1,k.2,Nat.add_zero]
  rfl

def previous (f : Events) : Joined.Report :=
  let r := run ⟨f,[]⟩
  ⟨r.file.original,r.stage,r.answers.map (fun u => (u.1,priorRow u.2))⟩

theorem unchanged (f : Events) : previous f=Public.evaluate (.joined f) := by
  change Joined.Report.mk f f.gate ((rows ⟨f,[]⟩).map _)=⟨f,f.gate,f.rows⟩
  have h : inside ⟨f,[]⟩=true := rfl
  by_cases k : f.gate=.ready
  · simp only [rows,h,k,if_true,and_self,Events.rows,List.map_map,Function.comp_def,
        priorResult f (f.supported.mp k)]
  · simp only [rows,h,k,if_false,false_and,Events.rows,List.map]

end Dogma.Joined.Payments
