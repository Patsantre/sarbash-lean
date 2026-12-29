import Dogma.AssignmentLocal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local
open Cession LocalKey

def risk (x : Docket) (v : Liability) (xs : List Accepted) (b : Bool) : Except Fault Finding :=
  if LocalKey.different (ref x) then
    .ok (basis (translate x) v (xs.map (link (ref x))) b)
  else .error .duplicate

theorem risk_iff (x v xs b) : risk x v xs b=.ok (.ok (.ok .yes)) ↔
    opportunity x=.ok (.ok (.ok .yes)) ∧ Retained x v xs b := by
  cases g : LocalKey.different (ref x) <;>
    simp [risk,opportunity,g,recourse,Retained,sameDocument]

structure Review where
  acquired : Except Refusal Share
  possibility : Except Fault Finding
  response : Option (Except Fault Actual)
  general : Except Fault Finding
  byAgreement : List (Bool × Except Fault Finding)
  deriving Repr

def inspect (x : Docket) (q : Option Document) (xs : List Accepted) (consent : Evidence) : Review :=
  ⟨title x,opportunity x,q.map (answer x),risk x .general xs true,
    consent.options.map fun b => (b,risk x .accepted xs b)⟩

theorem considered (x q xs e s z) :
    (inspect x q xs e).response=some (.ok (.ok (.ok (.posted s z)))) ↔
    ∃ p,q=some p ∧ AcceptedAct x p s z := by
  cases q <;> simp [inspect,allowed]

theorem covers (x q xs e b) :
    (b,.ok (.ok (.ok .yes)))∈(inspect x q xs e).byAgreement ↔
    e.allows b=true ∧ (∃ p s z,AcceptedAct x p s z) ∧
      ¬(b=true ∧ ∃ a∈xs,normalize a=named x.f) := by
  simp [inspect,List.mem_map,Evidence.option_iff,risk_iff,Retained,possible_iff]
  exact ⟨fun ⟨_,p,rfl,k⟩ => ⟨p,k⟩,fun ⟨p,k⟩ => ⟨b,p,rfl,k⟩⟩

theorem general (x q xs e) : (inspect x q xs e).general=.ok (.ok (.ok .yes)) ↔
    ∃ p s z,AcceptedAct x p s z := by
  simp [inspect,risk_iff,Retained,possible_iff]

theorem balances (x q s z) (a : answer x q=.ok (.ok (.ok (.posted s z)))) :
    z.cash+s.prior.b.units+z.left+z.net=x.f.price.initial.b.units ∧
    z.counter+z.net=x.f.counter.b.units ∧ z.left+z.net=s.acquired.b.units ∧
    z.cash=paid x.f.price ∧ 0<z.net ∧ z.net≤q.n.what.amount ∧
    (z.net=q.n.what.amount ∨ z.left=0 ∨ z.counter=0) ∧
    reciprocal x.f.counter.b s.acquired.b=false ∧ q.n.what.toParty≠x.f.counter.b.debtor :=
  (Papers.sameTitle _ _ _ _ ((authorized ..).mpr ((allowed ..).mp a).2)).2

theorem paperwork (x q s z) (a : answer x q=.ok (.ok (.ok (.posted s z)))) :
    title x=.ok s ∧ opportunity x=.ok (.ok (.ok .yes)) ∧
    Verified.Within x.controls q.n ∧
    x.bars.original=x.f.price.initial.b ∧ x.bars.counter=x.f.counter.b ∧
    x.bars.complete=.yes ∧ Identifies (ref x) q ∧ q.n.what.received=some x.instant := by
  obtain ⟨u,t,o⟩ := limitsRespected _ _ _ _ a
  obtain ⟨g,_,_,⟨v,_⟩,_,_,_,_,_,_,_,_,_,_,r,_⟩ := (allowed ..).mp a
  have checkBars (f : File) (x : Docket) (j : Window.survey x.f x.instant x.bars=some f) :
      x.bars.original=x.f.price.initial.b ∧ x.bars.counter=x.f.counter.b ∧ x.bars.complete=.yes := by
    unfold Window.survey at j
    split at j <;> simp_all [guard]
  have k := checkBars _ _ v
  exact ⟨t,o,u,k.1,(sameBars ..).mp k.2.1,k.2.2,g,r⟩

end Dogma.Offset.Triangle.ByAssignment.Current.Papers.Local
