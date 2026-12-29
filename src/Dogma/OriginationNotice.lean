import Dogma.OriginationPapers
import Dogma.AlertJoint



set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Source
open Transfer Transfer.SuretyOutcome
open Secondary.Triangle (Money)

def formed (c : Cover) := match c.i.check with | .ok _ => true | .error _ => false
theorem formation (c : Cover) : formed c=true ↔ Founded c.i := by
  rw [←founded]
  cases h : c.i.check <;> simp [formed,h]

def cap (c : Cover) := min c.original.units (c.i.totalPaymentLimit.getD c.original.units)
def ceiling (c : Cover) (ps : List Money) (f : File) :=
  min (cap c) (c.original.units-volume c.original f.p.called ps)

def connected (c : Cover) (f : File) :=
  formed c && c.enabled==.yes && c.i.covers .principal &&
  c.i.selects c.original.key c.original.debtor c.original.creditor &&
  monetary c.original && c.i.route==.solidary &&
  f.p.obligation.debt==c.original && f.p.obligation.additional==c.i.surety &&
  f.p.obligation.effective && f.p.obligation.basis==.security false &&
  f.p.obligation.opened.day==c.i.effectiveFrom && f.p.obligation.opened.through f.p.called &&
  c.i.activeOn f.p.called.day && c.terms.due.through f.p.called &&
  f.p.obligation.bound==cap c

def Names (c : Cover) (f : File) :=
  Founded c.i ∧ c.enabled=.yes ∧ c.i.covers .principal=true ∧
  c.i.selects c.original.key c.original.debtor c.original.creditor=true ∧
  Pecuniary c.original ∧ c.i.route=.solidary ∧ f.p.obligation.debt=c.original ∧
  f.p.obligation.additional=c.i.surety ∧ f.p.obligation.effective=true ∧
  f.p.obligation.basis=.security false ∧ f.p.obligation.opened.day=c.i.effectiveFrom ∧
  f.p.obligation.opened.through f.p.called=true ∧ c.i.activeOn f.p.called.day=true ∧
  c.terms.due.through f.p.called=true ∧ f.p.obligation.bound=cap c

theorem same (c f) : connected c f=true ↔ Names c f := by
  simp [connected, Names, formation,monetary_iff,and_assoc]

def serials (f : File) :=
  f.p.callId :: ((f.p.suit.map Prod.fst).toList ++ f.letters.map Item.uid ++ f.joined.map Item.uid)
def announced (c : Cover) (birth : Moment) (ps : List Money) (verified : Evidence) (f : File) :=
  connected c f && verified==.yes && birth.through c.terms.due &&
  Trace.ordered ps && ps.all (fun e => birth.through e.time && e.time.earlier f.stop &&
    e.time != f.p.called && c.original.direct e) &&
  f.p.called.earlier f.stop &&
  f.p.suit.all (fun u => f.p.called.through u.2) &&
  decide (0<f.p.amount ∧ f.p.amount≤ceiling c ps f) &&
  EventKeys.distinct (serials f ++ ps.map Item.uid) &&
  EventKeys.distinct (f.issues.map Defect.id) && EventKeys.distinct (f.proof.map Paper.id) &&
  !f.agreement

def Open (c : Cover) (birth : Moment) (ps : List Money) (verified : Evidence) (f : File) :=
  Names c f ∧ verified=.yes ∧ birth.through c.terms.due=true ∧
  Trace.Admissible ps ∧ (∀ e ∈ ps, birth.through e.time=true ∧ e.time.earlier f.stop=true ∧
    e.time≠f.p.called ∧ Qualifies c.original e) ∧ f.p.called.earlier f.stop=true ∧
  f.p.suit.all (fun u => f.p.called.through u.2)=true ∧
  0<f.p.amount ∧ f.p.amount≤cap c ∧
  (∃ n, Received c.original f.p.called ps n ∧ f.p.amount+n≤c.original.units) ∧
  EventKeys.Unique (serials f ++ ps.map Item.uid) ∧
  EventKeys.Unique (f.issues.map Defect.id) ∧ EventKeys.Unique (f.proof.map Paper.id) ∧
  f.agreement=false

theorem before (c birth ps ok f) : announced c birth ps ok f=true ↔ Open c birth ps ok f := by
  simp [announced, Open, same,Trace.ordered_iff,List.all_eq_true,direct_iff,ceiling,
    EventKeys.distinct_iff,and_assoc,←received_iff,Nat.le_min]
  omega

structure Instruction where
  mustTell : List Defect
  notTold : List Defect
  mustSend : List Paper
  notSent : List Paper
  deriving Repr, DecidableEq

def advice (r : Report) : Instruction := ⟨r.mustTell,r.notTold,r.mustSend,r.notSent⟩

def inquiry (c : Cover) (birth : Moment) (ps : List Money) (verified : Evidence)
    (f : File) (w : Basis) (v : View) :=
  if announced c birth ps verified f then some (advice (report w v (atPayment f))) else none

theorem request (c birth ps ok f w v r) :
    inquiry c birth ps ok f w v=some r ↔
      Open c birth ps ok f ∧ r=advice (report w v (atPayment f)) := by
  cases h : announced c birth ps ok f <;> simp [inquiry,←before,h,eq_comm]

theorem notify (c birth ps ok f w v r) (h : inquiry c birth ps ok f w v=some r) (d) :
    d∈r.mustTell ↔ notice w (atPayment f).p f.stop f.letters f.joined=true ∧
      d∈f.issues ∧ d.available.earlier f.stop=true := by
  rw [((request ..).mp h).2]
  simp [advice,report,needs,List.mem_filter,due,atPayment,and_assoc,and_left_comm,and_comm]

theorem remaining (c birth ps ok f w v r) (h : inquiry c birth ps ok f w v=some r) (d) :
    d∈r.notTold ↔ d∈r.mustTell ∧ returned (atPayment f) d.available d.id f.told=false := by
  rw [((request ..).mp h).2]
  simp [advice,report,pending,List.mem_filter,atPayment]

theorem proof (c birth ps ok f w v r) (h : inquiry c birth ps ok f w v=some r) (g) :
    g∈r.notSent ↔ returned (atPayment f) g.available g.id f.sent=false ∧
      ((v=.byRequest ∧ Demand.owes w (atPayment f) g=true) ∨
       ((∃ k, v=.byDefect k) ∧ g∈f.proof ∧
         ∃ d∈needs w (atPayment f), needed .objection (atPayment f) d g=true)) := by
  rw [((request ..).mp h).2]
  exact evidence w v (atPayment f) g
end Dogma.Personal.Alert.Arrangement.Source
