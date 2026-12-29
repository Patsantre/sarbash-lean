import Dogma.DefenceAfterPayment




set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)


def Title (c : Cover) (a : Joint) (h : History) (q : Bond) :=
  Surplus.Facts c a.birth a.previous a.complete h.raw ∧
  OriginalReceipt.Grounded c a q.units ∧ h.raw.stop = a.actual.time ∧
  q.units ≤ h.raw.p.amount ∧ a.actual.uid ∉ serials h.raw ∧
  q = {c.original with creditor := c.i.surety, units := q.units}

def Frame (c : Cover) (a : Joint) (h : History) (x : Filing) (r : Item Bond) (d : Defect) :=
  Registered c h ∧ Presented c h.raw x ∧ Later c a h.raw r ∧
    d ∈ h.raw.issues ∧ Title c a h r.what

theorem title_iff {c h} (reg : Registered c h) (a w v q) :
    (∃ y, Portion.review c a (before c h) w v = some y ∧ q = y.title.successor) ↔
    Title c a h q := by
  rw [Title,← OriginalReceipt.grounded_iff]
  constructor
  · rintro ⟨y,hv,rfl⟩
    obtain ⟨s,t,l,u,k,_⟩ := (Portion.review_iff ..).mp hv
    obtain ⟨b,_,_,_,n,_⟩ := OriginalReceipt.amounts t
    exact ⟨(facts_iff reg ..).mp ((Surplus.ask_iff ..).mp s).1,⟨_,t,rfl⟩,
      l,u,k,by rw [n,b]⟩
  · rintro ⟨f,⟨z,t,n⟩,l,u,k,b⟩
    have link : Linked c a (before c h) z :=
      ⟨(facts_iff reg ..).mpr f,(OriginalReceipt.transfer_iff ..).mp t,l,n.symm ▸ u,k⟩
    obtain ⟨y,hv,rfl⟩ := Option.map_eq_some'.mp ((Portion.title_iff c a _ w v z).mpr link)
    obtain ⟨right,_,_,_,amt,_⟩ := OriginalReceipt.amounts t
    exact ⟨_,hv,b.trans (by rw [← n,amt,right])⟩



def Forfeit (c : Cover) (h : History) (w : Basis) (v : View) (d : Defect) :=
  Held h d ∧ Trigger c h.raw w ∧ Shortfall (before c h) v d



def barred (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) : Option Bool :=
  if registered c h = true ∧ x = filing c h.raw ∧ Later c a h.raw r ∧ d ∈ h.raw.issues then
    (Portion.review c a (before c h) w v).bind fun y =>
      if r.what = y.title.successor then some (decide (d ∈ y.lost)) else none
  else none

theorem barred_iff (c a h x w v r d k) :
    barred c a h x w v r d = some k ↔
    Frame c a h x r d ∧ (k = true ↔ Forfeit c h w v d) := by
  rw [barred,Frame,← registered_iff,← filing_iff]
  split
  · next m =>
    have reg := (registered_iff ..).mp m.1
    simp only [m.1,m.2.1,m.2.2.1,m.2.2.2,true_and,← title_iff reg a w v r.what]
    cases hv : Portion.review c a (before c h) w v with
    | none => simp
    | some y =>
      have lost : d ∈ y.lost ↔ Forfeit c h w v d := by
        rw [(Portion.lists hv d).1,held_iff]; rfl
      by_cases eq : r.what = y.title.successor
      · cases k <;> simp [eq,lost] <;> exact fun _ => m.2.2.1
      · simp [eq]
  · next m =>
    exact ⟨fun z => by contradiction,fun z => (m ⟨z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1⟩).elim⟩


theorem prior_iff (c a h x w v r d) :
    barred c a h x w v r d = some true ↔ Frame c a h x r d ∧
      ∃ b, instruct c a.birth a.previous a.complete h x w v = some b ∧
        d ∈ b.instruction.mustTell ∧ Surplus.Gap v b.instruction d := by
  rw [barred_iff,eq_self_iff_true,true_iff]
  refine and_congr_right fun m => ?_
  constructor
  · rintro ⟨u,t,g⟩
    obtain ⟨b,p,i⟩ := (duty_iff c a.birth a.previous a.complete h x w v d).mpr
      ⟨⟨m.1,m.2.1,m.2.2.2.2.1⟩,t,u⟩
    have a0 := initial p
    exact ⟨b,p,i,(shortfall_iff a0 d).mpr
      ⟨(trigger_iff ((Surplus.ask_iff ..).mp a0).1 w).mpr t,g⟩⟩
  · rintro ⟨b,p,i,g⟩
    obtain ⟨_,t,u⟩ := (duty_iff ..).mp ⟨b,p,i⟩
    exact ⟨u,t,((shortfall_iff (initial p) d).mp g).2⟩



inductive Cut where
  | payment | collection | origin
  deriving Repr, DecidableEq

def Within (h : History) (d : Defect) : Cut → Prop
  | .payment => InForce h d h.raw.stop
  | .collection => True
  | .origin => (h.dates d.id).arose.earlier h.raw.stop = true

def within (h : History) (d : Defect) : Cut → Bool
  | .payment => alive h d h.raw.stop
  | .collection => true
  | .origin => (h.dates d.id).arose.earlier h.raw.stop

theorem within_iff (h d cut) : within h d cut = true ↔ Within h d cut := by
  cases cut <;> simp [within,Within,alive_iff]



inductive Outcome where
  | mayRaise | lost | outside | inactive
  deriving Repr, DecidableEq

def resolve (h : History) (d : Defect) (t : Moment) (cut : Cut) (loss : Bool) : Outcome :=
  if alive h d t then
    if within h d cut then if loss then .lost else .mayRaise
    else .outside
  else .inactive

def decideCase (c : Cover) (a : Joint) (h : History) (x : Filing) (w : Basis)
    (v : View) (r : Item Bond) (d : Defect) (cut : Cut) : Option Outcome :=
  (barred c a h x w v r d).map (resolve h d r.time cut)



def Meaning (c : Cover) (h : History) (w : Basis) (v : View)
    (r : Item Bond) (d : Defect) (cut : Cut) : Outcome → Prop
  | .mayRaise => InForce h d r.time ∧ Within h d cut ∧ ¬ Forfeit c h w v d
  | .lost => InForce h d r.time ∧ Within h d cut ∧ Forfeit c h w v d
  | .outside => InForce h d r.time ∧ ¬ Within h d cut
  | .inactive => ¬ InForce h d r.time

theorem resolve_iff {c h w v r d cut k} (e : k = true ↔ Forfeit c h w v d) (z) :
    resolve h d r.time cut k = z ↔ Meaning c h w v r d cut z := by
  cases z <;> cases l : alive h d r.time <;> cases t : within h d cut <;>
    cases k <;> simp [Meaning,resolve,← alive_iff,← within_iff,← e,l,t]

theorem decision_iff (c a h x w v r d cut z) :
    decideCase c a h x w v r d cut = some z ↔
      Frame c a h x r d ∧ Meaning c h w v r d cut z := by
  rw [decideCase,Option.map_eq_some']
  constructor
  · rintro ⟨k,b,e⟩
    obtain ⟨f,m⟩ := (barred_iff ..).mp b
    exact ⟨f,(resolve_iff m z).mp e⟩
  · rintro ⟨f,m⟩
    by_cases g : Forfeit c h w v d
    · have e := iff_of_true (rfl : true = true) g
      exact ⟨_,(barred_iff ..).mpr ⟨f,e⟩,(resolve_iff e z).mpr m⟩
    · have e := iff_of_false Bool.false_ne_true g
      exact ⟨_,(barred_iff ..).mpr ⟨f,e⟩,(resolve_iff e z).mpr m⟩

theorem none_iff (c a h x w v r d cut) :
    decideCase c a h x w v r d cut = none ↔ ¬ Frame c a h x r d := by
  constructor
  · intro no f
    have e : ∃ k : Bool, k = true ↔ Forfeit c h w v d := by
      by_cases g : Forfeit c h w v d
      · exact ⟨true,iff_of_true rfl g⟩
      · exact ⟨false,iff_of_false Bool.false_ne_true g⟩
    obtain ⟨k,hk⟩ := e
    rw [decideCase,(barred_iff ..).mpr ⟨f,hk⟩] at no
    contradiction
  · intro n
    cases y : decideCase c a h x w v r d cut with
    | none => rfl
    | some z => exact (n ((decision_iff ..).mp y).1).elim

end Dogma.Personal.Alert.AfterPayment
