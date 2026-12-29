import Dogma.FaultConsistent
import Dogma.LateAccident
set_option autoImplicit false
namespace Dogma.Redress.Fault

theorem dated (u v a t) (h : a.wrongful.atTime.earlier a.breach.event=true)
    (present : a.wrongful.fact=.yes ∨ a.wrongful.fact=.no) :
    resolve u v a t=.inconsistent := by
  have q : a.breach.event.through a.wrongful.atTime=false := by
    rw [←Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at h
    omega
  rcases present with yes|no <;> simp_all [resolve,invalidRecord,attributed]

namespace Trials
def evaluation (s : Nat) (f : Evidence) : File :=
  {file false missing missing 8 with wrongful:=⟨day s,f⟩}
theorem findings :
    decideAt (evaluation 3 .no) 8=.inconsistent ∧
    decideAt (evaluation 3 .yes) 8=.inconsistent ∧
    decideAt (evaluation 3 .unknown) 8=.pending ∧
    decideAt (evaluation 4 .no) 8=.lawful ∧
    decideAt (evaluation 5 .no) 4=.pending ∧
    decideAt (evaluation 5 .no) 5=.lawful ∧
    decideAt (evaluation 5 .yes) 8=.burden ∧
    decideAt {evaluation 5 .yes with review:=⟨⟨day 1,.yes⟩,⟨day 3,.yes⟩⟩} 8=.diligent := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Fault

namespace Dogma.Redress.Delay

theorem whichBreach (w u c a t x l b) (h : award w u c a t x l=some b) :
    a.breach.debt=c.debt ∧ a.breach.kind=.missing ∧ c.debt.debtor≠c.debt.creditor ∧
    lateDebt c x.unit a.breach.event=true ∧ a.breach.event.earlier x.occurred=true ∧
    (u=.liable → Fault.liable (Fault.resolve .business .text a t)=.yes) := by
  obtain ⟨p,k,d,_,_,_,_,_,⟨s,f⟩,alt⟩ := (shifts ..).mp ((loss_iff ..).mp h).2.1
  refine ⟨p.symm,k,d,f _ (by simp [Moment.through]) s,s,?_⟩
  intro m
  rw [m] at alt
  exact (alt.resolve_left (by decide)).2

theorem stronger (w c a t x l b) :
    award w .liable c a t x l=some b ↔
      award w .late c a t x l=some b ∧ Fault.liable (Fault.resolve .business .text a t)=.yes := by
  rw [loss_iff,loss_iff,shifts,shifts]
  constructor
  · rintro ⟨q,⟨d,k,p,r,j,i,v,n,g,alt⟩,f⟩
    exact ⟨⟨q,⟨d,k,p,r,j,i,v,n,g,.inl rfl⟩,f⟩,(alt.resolve_left (by decide)).2⟩
  rintro ⟨⟨q,⟨d,k,p,r,j,i,v,n,⟨s,g⟩,_⟩,f⟩,u⟩
  exact ⟨q,⟨d,k,p,r,j,i,v,n,⟨s,g⟩,.inr ⟨g _ (by simp [Moment.through]) s,u⟩⟩,f⟩

theorem independentFile (w c a a' t x l) (h : a.breach=a'.breach) :
    award w .late c a t x l=award w .late c a' t x l := by
  simp [award,bears,shifted,h]

theorem responsibilityAtLoss (w c a t x l b)
    (s : Fault.standard .business a.facts a.breach.event=.fault)
    (h : award w .liable c a t x l=some b) :
    Fault.observedBearer .business a t=some (a.breach.debt.debtor,a.breach.event) := by
  have z := ((stronger ..).mp h).2
  obtain ⟨reg,k,att,f,u⟩ := Fault.positiveRecord _ _ _ _ z
  obtain ⟨d,g⟩ := (Fault.attributed_iff ..).mp att
  rw [Fault.observed_iff,Fault.bearer_iff]
  exact ⟨⟨reg.1,k,d,f,s,rfl⟩,rfl,g,u⟩

namespace Trials
open Fault.Trials (day)
def accidentAt (c a) :=
  let take := fun u => (award .independent u c a (day 8) (lost 3) (loss true)).map Bond.units
  (take .liable,take .late)

theorem against :
    let a := fault 2 false
    let yes := (some 40,some 40)
    let no := (none,none)
    accidentAt base a=yes ∧
    accidentAt base {a with breach:={a.breach with kind:=.forbidden}}=no ∧
    accidentAt base {a with breach:={a.breach with kind:=.defective}}=no ∧
    accidentAt base {a with breach:={a.breach with kind:=.none}}=no ∧
    accidentAt base {a with wrongful:=⟨day 1,.yes⟩}=(none,some 40) ∧
    accidentAt base (fault 2 true)=(none,some 40) ∧
    accidentAt (history 2 2 7) a=no ∧ accidentAt (history 2 3 7) a=no ∧
    accidentAt (history 2 4 7) a=yes := by
  intro a yes no; repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Delay
