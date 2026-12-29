import Dogma.OriginationNotice


set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Source
open Transfer Transfer.SuretyOutcome
open Papers.Listing.Bundle (account unpaid fromTitle)

def procedure (c : Cover) (a : Joint) (f : File) (q : Bond) (z : Result) :=
  announced c a.birth a.previous a.complete f && f.stop==z.date && q==z.successor &&
  decide (z.successor.units≤f.p.amount) && decide (a.actual.uid∉serials f)

def reconsider (c : Cover) (a : Joint) (f : File) (w : Basis) (v : View) (q : Bond) :=
  (joint c a).bind fun z => if procedure c a f q z then some (report w v (atPayment f)) else none

theorem criterion (c a f w v q r) :
    reconsider c a f w v q=some r ↔
    Open c a.birth a.previous a.complete f ∧
    (∃ z, joint c a=some z ∧ f.stop=z.date ∧ q=z.successor) ∧
    q.units≤f.p.amount ∧ a.actual.uid∉serials f ∧ r=report w v (atPayment f) := by
  have gate (z : Result) : procedure c a f q z=true ↔ Open c a.birth a.previous a.complete f ∧
      f.stop=z.date ∧ q=z.successor ∧ q.units≤f.p.amount ∧ a.actual.uid∉serials f := by
    simp [procedure,before,and_assoc]
    intro _ _ h; simp [h]
  have test (p : Bool) (result : Report) :
      (if p then some result else none)=some r ↔ p=true ∧ r=result := by
    cases p <;> simp [eq_comm]
  cases t : joint c a with
  | none => simp [reconsider,t]
  | some z =>
    rw [reconsider,t]
    change (if procedure c a f q z then some (report w v (atPayment f)) else none)=some r ↔ _
    rw [test,gate]
    simp [and_assoc]

theorem sameAnswer (c a f w v q r) (h : reconsider c a f w v q=some r) :
    inquiry c a.birth a.previous a.complete f w v=some (advice r) ∧
    ∃ z, Collateral.titleOf (account c a (unpaid c a))=some z ∧ f.stop=a.actual.time ∧
      q={c.original with creditor:=c.i.surety,units:=min (unpaid c a) a.actual.what.units} ∧
      q=z.successor ∧ z.held+q.units=unpaid c a := by
  obtain ⟨openFile,⟨z,hz,e,k⟩,_,_,rfl⟩ := (criterion ..).mp h
  obtain ⟨t,l,m,_,p,_⟩ := fromTitle _ _ _ hz
  exact ⟨(request ..).mpr ⟨openFile,rfl⟩,z,t,e.trans p,k.trans l,k,by rw [k,m]⟩

theorem objection (c a f w v q r) (h : reconsider c a f w v q=some r) (d) :
    d∈r.lostIssues ↔ d∈f.issues ∧ excludedBy w v (atPayment f) d=true := by
  rw [((criterion ..).mp h).2.2.2.2]
  exact List.mem_filter

theorem priorDuty (c a f w v q r) (h : reconsider c a f w v q=some r) (d) (m : d∈r.lostIssues) :
    d∈r.mustTell ∧ d.available.earlier f.stop=true ∧
     notice w (atPayment f).p f.stop f.letters f.joined=true := by
  have dueNow := demands _ _ _ _ (((objection _ _ _ _ _ _ _ h d).mp m).2)
  have must : d∈r.mustTell := by
    rw [((criterion ..).mp h).2.2.2.2]; exact dueNow
  have k := (notify _ _ _ _ _ _ _ _ (sameAnswer _ _ _ _ _ _ _ h).1 d).mp must
  exact ⟨must,k.2.2,k.1⟩

theorem silent (c a f w v q r) (h : reconsider c a f w v q=some r)
    (no : notice w (atPayment f).p f.stop f.letters f.joined=false) :
    r.lostIssues=[] := by
  cases l : r.lostIssues with
  | nil => rfl
  | cons d ds =>
    have m : d∈r.lostIssues := by simp [l]
    have n := (priorDuty _ _ _ _ _ _ _ h d m).2.2
    rw [no] at n
    contradiction

theorem oldAnswer (c a f w v q r t) (h : reconsider c a f w v q=some r)
    (matchOld : offer (account c a (unpaid c a)) f none w v q=some t) :
    r=t ∧ ∀ d, d∈r.lostIssues ↔ earlierRule (account c a (unpaid c a)) f w v q d=some true := by
  have now := ((criterion ..).mp h).2.2.2.2
  have old := ((issued ..).mp matchOld).2.2.2
  have eq : r=t := now.trans old
  rw [eq]
  exact ⟨rfl,fun d => sanctions _ _ _ _ _ _ _ matchOld d⟩
end Dogma.Personal.Alert.Arrangement.Source
