import Dogma.CessionTrials
set_option autoImplicit false

namespace Dogma.Cession.Public
open Life Life.Ledger Revision Integrated Mixed
theorem phases (a : Life.Model.Answer) :
    a.incoming.participates = some true ↔
      a.transfer.phase = .replacement ∨ ∃ c, a.transfer.phase = .acceptance c := by
  change a.transfer.active = some true ↔ _
  unfold Life.Transfer.Result.active
  cases a.transfer.phase <;> simp

theorem present {s : Request} {p : Policy} {z : Report} (h : Integrated.evaluate s p = .ok z) :
    Revision.evaluate s.input = .ok z.answer ∧
    (z.answer.principal.incoming.participates = some true ↔
      z.answer.principal.transfer.phase = .replacement ∨
      ∃ c, z.answer.principal.transfer.phase = .acceptance c) ∧
    z.answer.principal.original.creditor = z.answer.principal.incoming.creditor ∧
    z.answer.principal.book.remaining + z.answer.principal.book.credited =
      s.input.story.raw.terms.principal := by
  have run := (Integrated.graph.mp h).1.primary
  exact ⟨run,phases _,rfl,(B.mixed (Revision.accepted run).1).1.sound.balance.allocation⟩
end Dogma.Cession.Public

namespace Dogma.Cession.Trials
open Archive



def carrier (paid key : Nat) :=
  let k := if key = 1 then 7 else 8
  let t : Moment := ⟨3,1⟩
  let e : Receipt := ⟨11,⟨14,17,t,⟨k,6,3,.money 1,paid⟩⟩,paid⟩
  Event.mk {m with date:=t} (.expense (.insurance 12 ⟨12,(claim 80).b,e.delivery⟩ 2) e) (some ⟨6,1⟩)

def insurance (seen excluded intent same key paid : Nat) :=
  if onLoss (excluded==1) (intent==1) (same==1) then
    match explain (claim 80) (carrier paid key) ⟨seen,3⟩ (some true) with
    | .undetermined => [2,0,0,20]
    | .shifted a => [1,a.acquired.b.units,a.prior.b.units,20]
    | _ => [0,0,80,20]
  else [0,0,80,20]

def statute (target replaceLaw paid : Nat) :=
  let role := fun k => sheet k target (replaceLaw==1)
  [role 1,role 2,role 3,role 4,if role 4 = 1 then paid else 0,100-paid,(role 4 == 3).toNat]

theorem previous :
    insurance 5 0 0 1 1 60 = [2,0,0,20] ∧ insurance 6 0 0 1 1 60 = [1,60,20,20] ∧
    insurance 6 0 0 1 8 60 = [0,0,80,20] ∧ insurance 6 0 0 1 1 90 = [1,80,0,20] ∧
    insurance 6 1 0 1 1 60 = [0,0,80,20] ∧ insurance 6 1 1 1 1 60 = [1,60,20,20] ∧
    insurance 5 1 1 0 1 60 = [0,0,80,20] ∧
    statute 3 1 20 = [0,0,3,1,20,80,0] ∧ statute 4 0 20 = [0,0,0,2,0,80,0] ∧
    statute 4 1 20 = [0,0,0,3,0,80,1] := by decide

end Dogma.Cession.Trials
