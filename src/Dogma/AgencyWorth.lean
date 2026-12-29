import Dogma.AgencyRelease
import Dogma.RecoveryLink


set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace Dogma.Redress.Release.Worth.Forwarded
open Exchange.Batch (Entries seen)
open Agency.Ledger Postings

def all (v : Recipient.Reading) (ys : Entries) (a : EvidenceBook) :=
  ys++postings v a
def item (c : Case) (v ys a t) := file c (all v ys a) t

def separate (x : File) (ys : Entries) :=
  ys.all fun y => y.deal != x.main.deal || (y.what.forKey != x.fineId && y.what.forKey != x.lossId)

def documents (c v ys a t) :=
  let x := item c v ys a t
  linked x a && EventKeys.disjoint ys (originals a) && separate x ys

def Contents (c v ys a t) :=
  let x := item c v ys a t
  Both x a ∧ (∀ e∈ys,∀ u∈originals a,e.uid≠u.uid) ∧
  ∀ y∈ys,y.deal≠x.main.deal ∨ y.what.forKey≠x.fineId ∧ y.what.forKey≠x.lossId

theorem documents_iff (c v ys a t) : documents c v ys a t=true ↔ Contents c v ys a t := by
  simp [documents,Contents,Postings.exact,EventKeys.disjoint_iff,separate,List.all_eq_true,and_assoc]

theorem sumAppend (s t b) (ys zs : Entries) (h : ∀ y∈ys,b.direct y=false) :
    volume b t ((seen (ys++zs) t).filter (fun e => Moment.through s e.time))=
    volume b t (zs.filter (fun e => s.through e.time)) := by
  unfold seen
  induction ys with
  | nil =>
    simp only [List.nil_append]
    clear h
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      cases r : z.time.through t <;> cases q : s.through z.time <;> simp [volume,q,r,ih]
  | cons y ys ih =>
    have k := ih (fun z u => h z (List.mem_cons_of_mem _ u))
    cases r : y.time.through t <;> cases q : s.through y.time <;>
      simp [volume,r,q,h y (by simp),k]

theorem compatible (x : File) (ys : Entries) (h : separate x ys=true) (b : Bond)
    (j : b.deal=x.main.deal) (l : b.key=x.fineId ∨ b.key=x.lossId) :
    ∀ y∈ys,b.direct y=false := by
  simp only [separate,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at h
  intro y m
  apply Bool.eq_false_iff.mpr
  intro k
  have a := (direct_iff ..).mp k
  have t := (h y m).resolve_left (fun d => d (a.1.trans j))
  exact l.elim (fun u => t.1 (a.2.1.trans u)) (fun u => t.2 (a.2.1.trans u))

theorem allPayments (c v ys a t) (h : Contents c v ys a t) :
    paid c.facts (all v ys a) t=computed v (item c v ys a t) a t := by
  let x := item c v ys a t
  have u : separate x ys=true := by
    simp only [separate,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
    exact h.2.2
  change ledger x t (seen (ys++postings v a) t)=computed v x a t
  rw [←amounts v x a t h.1]
  have k := sumAppend x.incident.event t (component x x.fineId x.fine) ys (postings v a)
    (compatible x ys u (charge x) rfl (.inl rfl))
  have l := sumAppend x.incident.event t (component x x.lossId x.separateLoss) ys (postings v a)
    (compatible x ys u (loss x) rfl (.inr rfl))
  simp only [ledger,k,l]

def assess (c v ys a t r d) :=
  if Trace.ordered (allBefore (ys++originals a) t) && parents a t && documents c v (seen ys t) (portion a t) t then review c (all v (seen ys t) (portion a t)) t r d else none

theorem record (c v ys a t r d z) : assess c v ys a t r d=some z ↔
    Trace.Admissible (allBefore (ys++originals a) t) ∧ Parents a t ∧
    Contents c v (seen ys t) (portion a t) t ∧ review c (all v (seen ys t) (portion a t)) t r d=some z := by
  simp only [assess,Defects.if_result,Bool.and_eq_true,Trace.ordered_iff,parents_iff,documents_iff,and_assoc]

theorem outcome (c v ys a t r d z) (h : assess c v ys a t r d=some z) :
    z.bill=computed v (item c v (seen ys t) (portion a t) t) (portion a t) t ∧
    z.applied+z.left.2=z.gap ∧
    z.results=decideAll c (all v (seen ys t) (portion a t)) t r d ∧
    ∀ p∈z.results,c.facts.complete=.yes →
      (p.covered=true ↔ c.exception=.ordinary ∧ whole r d z.bill=true) := by
  obtain ⟨_,_,b,u⟩ := (record ..).mp h
  obtain ⟨_,_,rfl⟩ := (report ..).mp u
  exact ⟨allPayments _ _ _ _ _ b,(charged d _).1,rfl,
    fun p m g => applies _ _ _ _ _ _ m g⟩
end Dogma.Redress.Release.Worth.Forwarded
