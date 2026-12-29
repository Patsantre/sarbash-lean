import Dogma.WorkTiming
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3300000
namespace Dogma.Forfeit.Court.Work
open Redress
open Redress.Fault.Trials (day)

theorem excluded (x s) :
    (Delay.lateDebt (calendar x false) 0 s=true ∧ Delay.lateDebt (calendar x true) 0 s=false) ↔
      0<x.price.units ∧ (deadline x).earlier s=true ∧ s.earlier x.paid=true ∧
      obstructs x=true ∧ x.promised.earlier s=true ∧
      (∀ d, x.impedimentFrom=some d → d.through s=true) ∧ s.earlier x.delivered=true := by
  have d : (x.delivered.through s=true) ↔ ¬s.earlier x.delivered=true := by
    simp only [Moment.through_iff,Moment.before_iff];omega
  rw [← Bool.not_eq_true,time,time,d,begins]
  simp only [Bool.false_eq_true,forall_const,imp_self,not_false_eq_true,
    and_true,true_implies]
  constructor
  · rintro ⟨⟨a,b,c,_⟩,k⟩
    have o : obstructs x=true := by
      apply Classical.byContradiction; intro h; exact k ⟨a,b,c,fun u => False.elim (h u)⟩
    have p : x.promised.earlier s=true ∧ (∀ t, x.impedimentFrom=some t → t.through s=true) := by
      apply Classical.byContradiction; intro h; exact k ⟨a,b,c,fun _ u => False.elim (h u)⟩
    exact ⟨a,b,c,o,p.1,p.2,by apply Classical.byContradiction; intro h; exact k ⟨a,b,c,fun _ _ => h⟩⟩
  · rintro ⟨a,b,c,o,f,u,z⟩
    exact ⟨⟨a,b,c,fun h => False.elim h⟩,fun h => h.2.2.2 o ⟨f,u⟩ z⟩

theorem dated_iff (n d t) :
    Fault.visible (dated n d) t=.yes ↔ (day n).through d.atTime=true ∧
      d.atTime.through t=true ∧ d.fact=.yes := by
  cases h : (day n).through d.atTime <;> cases y : d.atTime.through t <;>
    simp [dated,Fault.visible,h,y]

theorem application (k x e n a r z) (p : hear k x e n a r=some z) (less : r<a) :
    (∃ u ∈ e.requests, u.sender=x.price.debtor ∧ u.docket=k.docket ∧ u.penalty=k.fine ∧
      u.seeksReduction=true ∧ (day n).through u.filed=true ∧ u.filed.through e.heard=true) ∧
    (day n).through e.obvious.atTime=true ∧
    (day n).through e.extraordinary.atTime=true ∧ (day n).through e.danger.atTime=true := by
  obtain ⟨_,g,s,_,_,_,_,_,val⟩ := (heard_iff ..).mp p
  obtain ⟨_,_,_,op,_⟩ := (Work.exact ..).mp val
  have can := (op.resolve_left (Nat.ne_of_lt less)).1
  have ok := (power_iff ..).mpr can
  obtain ⟨_,v,⟨u,h,d,f,l,t,b⟩,w,y⟩ := (special (fileOf k x a) (afterCalculation n e) rfl rfl).mp ok
  obtain ⟨m,xs⟩ := List.mem_filter.mp h
  exact ⟨⟨u,m,b.resolve_right (by decide),d,f,l,xs,t⟩,
    ((dated_iff ..).mp v).1,((dated_iff ..).mp w).1,((dated_iff ..).mp y).1⟩

namespace Trials
def next := {job with promised:=⟨2,1⟩,faultOnly:=true}
def afterPay := {job with promised:=day 5,delivered:=day 6}
def middle := {job with impedimentFrom:=some ⟨1,1⟩}
def ahead := {filed 0 with heard:=day 7}
theorem intervals :
    worked next (report false) 20 20=none ∧
    worked next (report false) 40 40=some ⟨40,0,0,0,40⟩ ∧
    worked afterPay (report false) 40 40=some ⟨40,0,0,0,40⟩ ∧
    worked middle (report false) 30 30=some ⟨40,10,0,0,30⟩ ∧
    worked {job with impedimentFrom:=some (day 2)} (report false) 30 30=some ⟨40,10,0,0,30⟩ ∧
    worked {job with impedimentFrom:=some (day 3)} (report false) 40 40=some ⟨40,0,0,0,40⟩ ∧
    worked job ahead 20 10=none ∧ worked job ahead 20 20=some ⟨40,20,0,0,20⟩ ∧
    worked job {report true with requests:=ahead.requests} 20 10=none ∧
    worked job {report true with obvious:=ahead.obvious} 20 10=none ∧
    worked job {filed 4 with heard:=day 7} 20 10=some ⟨40,20,0,10,10⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Court.Work
