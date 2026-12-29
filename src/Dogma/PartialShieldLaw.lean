import Dogma.PartialShield
set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.PartialShield
open Arrangement Arrangement.Source Portion Fraction
open Fraction.Parallel (Cash)

def whole (i : Input) (d : Defect) : Point :=
  ⟨reference i.c i.h.raw,i.a.actual.uid,d,none⟩

def previous (i : Input) (d : Defect) :=
  Parallel.read i.c i.a i.h i.x i.w i.v i.r d i.p i.k

theorem oldBoundary (i d) (h : i.p.whole ≠ .yes) : previous i d = [] := by
  cases m : previous i d with
  | nil => rfl
  | cons a xs =>
    obtain ⟨es,u⟩ := a
    have y : (es,u) ∈ previous i d := by rw [m]; simp
    obtain ⟨⟨_,_,_,_,_,_,_,f,_⟩,_⟩ := (Parallel.answer_iff ..).mp y
    exact (h f).elim

theorem full_iff (i d b) : Valid i (whole i d) b ↔
    Over.RegisteredClaim i.c i.a i.h i.x i.r d {i.p with cash := []} b ∧
    Parallel.Checked i.a i.h i.r i.p b := by
  simp only [Valid,whole,Located,Point.flag,Over.RegisteredClaim,Over.ExactFile,
    seen,List.filter_nil,Option.isSome_none,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨r,x,l,t,⟨_,_,p,_⟩,f,e,w,a,g,q,ch⟩
    exact ⟨⟨r,x,l,p,t,f,e,w,a,g,q,.nil,by simp⟩,ch⟩
  · rintro ⟨⟨r,x,l,p,t,f,e,w,a,g,q,_⟩,ch⟩
    exact ⟨r,x,l,t,⟨trivial,trivial,p,by simp⟩,f,e,w,a,g,q,ch⟩


theorem legacy (i d es u) : (es,u) ∈ read i (whole i d) ↔ (es,u) ∈ previous i d := by
  rw [answer_iff,previous,Parallel.answer_iff]
  rw [Answered,Parallel.Answered,full_iff,and_assoc]
  rfl


theorem legacyList (i d) : read i (whole i d) = previous i d := by
  cases h : inspect i (whole i d) with
  | none =>
    have n : read i (whole i d) = [] := by simp [read,h]
    rw [n]
    cases p : previous i d with
    | nil => rfl
    | cons a xs =>
      obtain ⟨es,u⟩ := a
      have m : (es,u) ∈ previous i d := by rw [p]; simp
      have e := (legacy ..).mpr m
      rw [n] at e
      contradiction
  | some b =>
    have e := (inspect_iff ..).mp h
    obtain ⟨f,c⟩ := (full_iff ..).mp e
    have v := (Over.inspect_iff i.c i.a i.h i.x i.w i.v i.r d
      {i.p with cash := []} b (lostAtPayment i d)).mpr ⟨f,lost_iff e d⟩
    rw [read,h,previous,Parallel.read,v]
    simp only [if_pos ((Parallel.matches_iff ..).mpr c)]
    rfl

theorem available {i g es u} (h : (es,u) ∈ read i g) (z) :
    u.plea = some z ↔ 0 < amount g u ∧ Meaning i.c i.h i.w i.v i.r g.d i.k z := by
  obtain ⟨b,e,_,rfl⟩ := (entry ..).mp h
  rw [← status_iff e g]
  simp only [answer,amount]
  split <;> rename_i cond <;> simp [cond]

theorem noLoss {i g b} (h : Valid i g b) (no : Omission.Absent i.h.raw) (d) :
    ¬ Forfeit i.c i.h i.w i.v d := by
  rintro ⟨_,tr,_⟩
  obtain ⟨_,_,_,t,_⟩ := h
  have hit := (trigger_iff t.1 i.w).mpr tr
  rw [← Surplus.service,Omission.silent _ no i.w] at hit
  contradiction

theorem silent {i g es u} (h : (es,u) ∈ read i g) (no : Omission.Absent i.h.raw) :
    u.plea = some .mayRaise ↔
      0 < amount g u ∧ InForce i.h g.d i.r.time ∧ Within i.h g.d i.k := by
  rw [available h,Meaning,and_iff_left (noLoss ((answer_iff ..).mp h).1 no _)]

theorem noObject {i g es u} (h : (es,u) ∈ read i g) :
    u.plea = none ↔ ¬ ∃ j, u.cash.credited ≤ j ∧
      j < u.cash.credited + u.demand.credited ∧ Covers g j := by
  obtain ⟨b,_,_,rfl⟩ := (entry ..).mp h
  rw [← width_iff]
  simp only [answer]
  split <;> rename_i cond <;> simp [cond]



theorem sanction {i g es u} (h : (es,u) ∈ read i g) :
    u.plea = some .lost ↔
    0 < amount g u ∧ InForce i.h g.d i.r.time ∧ Within i.h g.d i.k ∧
    ∃ m, instruct i.c i.a.birth i.a.previous i.a.complete i.h i.x i.w i.v = some m ∧
      g.d ∈ m.instruction.mustTell ∧ Surplus.Gap i.v m.instruction g.d := by
  obtain ⟨⟨reg,x,_,t,_⟩,_⟩ := (answer_iff ..).mp h
  rw [available h,Meaning]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨held,tr,gap⟩
    obtain ⟨m,p,r⟩ := (AfterPayment.duty_iff i.c i.a.birth i.a.previous i.a.complete
      i.h i.x i.w i.v g.d).mpr ⟨⟨reg,x,t.1⟩,tr,held⟩
    exact ⟨m,p,r,(shortfall_iff (initial p) _).mpr ⟨(trigger_iff t.1 i.w).mpr tr,gap⟩⟩
  rintro ⟨m,p,r,s⟩
  obtain ⟨_,tr,held⟩ := (AfterPayment.duty_iff ..).mp ⟨m,p,r⟩
  exact ⟨held,tr,((shortfall_iff (initial p) _).mp s).2⟩

theorem accounts {i g es u} (h : (es,u) ∈ read i g) :
    u.title.units = OriginalReceipt.booked i.c i.a ∧
    u.cash.credited + u.cash.extra = volume u.title i.r.time es ∧
    u.cash.credited + u.cash.openAmount = u.title.units ∧
    u.demand.credited + u.demand.openAmount = u.cash.openAmount ∧
    u.demand.credited + u.demand.extra = i.r.what.units ∧
    u.demand.credited = min i.r.what.units (u.title.units - volume u.title i.r.time es) ∧
    amount g u ≤ u.demand.credited := by
  obtain ⟨b,e,_,rfl⟩ := (entry ..).mp h
  have size := congrArg Bond.units (title e).1
  refine ⟨size,?_,?_,?_,?_,?_,width_le ..⟩ <;>
    simp only [answer,balance,settle] <;> omega



theorem onCut (i g es b n) (no : Omission.Absent i.h.raw) :
    (∃ u, (es,u) ∈ read i g ∧ u.title = b ∧ amount g u = n ∧ u.plea = some .mayRaise) ↔
    Valid i g b ∧ Parallel.CutAt i.r.time (seen i.p i.r) es ∧
    (∃ m, Received b i.r.time es m ∧
      width g (min b.units m) (min (b.units - m) i.r.what.units) = n) ∧
    0 < n ∧ InForce i.h g.d i.r.time ∧ Within i.h g.d i.k := by
  constructor
  · rintro ⟨u,ok,rfl,rfl,yes⟩
    have facts := (silent ok no).mp yes
    obtain ⟨b,e,t,rfl⟩ := (entry ..).mp ok
    exact ⟨e,t,⟨_,(received_iff ..).mp rfl,rfl⟩,facts⟩
  rintro ⟨e,t,⟨m,p,q⟩,pos,l,w⟩
  have ok := (entry i g es _).mpr ⟨b,e,t,rfl⟩
  have eq : amount g (answer i g b es) = n := by
    rw [← (received_iff ..).mpr p] at q
    exact q
  exact ⟨_,ok,rfl,eq,(silent ok no).mpr ⟨eq.symm ▸ pos,l,w⟩⟩



theorem everyOrder (i g) (no : Omission.Absent i.h.raw) :
    (read i g ≠ [] ∧ ∀ es u, (es,u) ∈ read i g → u.plea = some .mayRaise) ↔
    ∃ b, Valid i g b ∧ InForce i.h g.d i.r.time ∧ Within i.h g.d i.k ∧
      ∀ es, Parallel.CutAt i.r.time (seen i.p i.r) es →
        ∃ j, volume b i.r.time es ≤ j ∧ j < b.units ∧
          j < volume b i.r.time es + i.r.what.units ∧ Covers g j := by
  have hit (es b) : 0 < amount g (answer i g b es) ↔
      ∃ j, volume b i.r.time es ≤ j ∧ j < b.units ∧
        j < volume b i.r.time es + i.r.what.units ∧ Covers g j := by
    rw [amount,width_iff]
    simp only [answer,balance,settle]
    constructor
    · rintro ⟨j,p,q,s⟩; exact ⟨j,by omega,by omega,by omega,s⟩
    · rintro ⟨j,p,q,r,s⟩; exact ⟨j,by omega,by omega,s⟩
  constructor
  · rintro ⟨ne,all⟩
    cases h : inspect i g with
    | none => exact (ne (by simp [read,h])).elim
    | some b =>
      have f := (inspect_iff ..).mp h
      have y := (entry i g _ _).mpr ⟨b,f,Parallel.allPaid ..,rfl⟩
      obtain ⟨_,live,w⟩ := (silent y no).mp (all _ _ y)
      refine ⟨b,f,live,w,fun es t => ?_⟩
      have a := (entry i g es _).mpr ⟨b,f,t,rfl⟩
      exact (hit es b).mp ((silent a no).mp (all _ _ a)).1
  rintro ⟨b,f,l,w,all⟩
  refine ⟨fun h => (empty_iff ..).mp h ⟨b,f⟩,fun es u m => (silent m no).mpr ⟨?_,l,w⟩⟩
  obtain ⟨c,r,t,rfl⟩ := (entry ..).mp m
  have eq := Option.some.inj (((inspect_iff ..).mpr f).symm.trans ((inspect_iff ..).mpr r))
  subst c
  exact (hit ..).mpr (all es t)

end Dogma.Personal.Alert.AfterPayment.PartialShield
