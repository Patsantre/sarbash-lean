import Dogma.ClaimByWire

set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee
open Liability (given codes)

theorem batch {q r} (h : r ∈ values q) :
    r ∈ Batch.answers (documents q) (claim q) (wires q) q.cut q.asOf :=
  (Batch.answers_iff ..).mpr ((values_iff ..).mp h).2

theorem fields {q r} (h : r ∈ values q) :
    q.file.proof.against=debt q ∧ q.file.proof.coveredBy=q.file.contract ∧
    q.cert.duty=q.file.contract ∧ q.cert.subject=q.file.interest ∧
    q.cert.insurance=.yes ∧ q.cert.loss=q.file.event.uid ∧
    r.insurer.b.debtor=q.file.event.what.actor ∧ r.original.b.creditor=q.file.event.what.affected ∧
    r.insurer.b.creditor=q.file.contract.debtor ∧
    r.insurer.b.basis=(debt q).basis ∧ r.insurer.b.source=(debt q).source ∧
    r.insurer.terms=q.file.assessment.terms ∧ r.original.terms=r.insurer.terms := by
  obtain ⟨_,v,_,_,z⟩ := (Batch.member ..).mp (batch h)
  obtain ⟨_,_,against,duty,loss,subject,cert,_⟩ := v.1.1.2.1
  rw [←z]
  refine ⟨against,duty,cert,subject,v.1.2.1,loss,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · change (debt q).debtor=_
    unfold debt
    cases q.title <;> rfl
  · change (debt q).creditor=_
    unfold debt
    cases q.title <;> rfl

theorem contract {q r src key} (h : r ∈ values q) (e : q.title=.contract src key) :
    q.file.proof.against.source=src ∧ r.insurer.b.key=key ∧
    r.insurer.b.basis=.agreement ∧ r.insurer.b.source=src ∧
    r.original.b.basis=.agreement ∧ r.original.b.source=src := by
  have w := (Batch.member ..).mp (batch h)
  rw [(fields h).1,←w.2.2.2.2]
  unfold claim debt
  simp only [e]
  repeat' first | apply And.intro | trivial | rfl

theorem amounts {q r} (h : r ∈ values q) :
    r.proved ≤ r.received ∧ r.received ≤ q.file.contract.units ∧
    r.supported.credited ≤ r.insurer.b.units ∧
    r.insurer.b.units + r.original.b.units = (debt q).units ∧
    r.insurer.b.units ≤ (debt q).units ∧ r.insurer.b.units ≤ r.received ∧
    r.insurer.b.units = (if r.covered && r.responsible then min (debt q).units r.received else 0) ∧
    r.supported.credited =
      (if r.covered && r.responsible then min (debt q).units r.proved else 0) ∧
    (r.actual.extra>0 ↔ r.covered=true ∧ r.responsible=true ∧ (debt q).units<r.received) := by
  obtain ⟨p,d,s,b,g,_⟩ := Batch.limits (batch h)
  refine ⟨p,d,g.symm ▸ s,by rw [g]; exact b,?_⟩
  have z := ((Batch.member ..).mp (batch h)).2.2.2.2
  rw [←z]
  cases r.covered <;> cases r.responsible <;> simp [assess,acquire,claim,exposure,right,settle] <;> omega


theorem documents_feed (f : Recipient.File) (xs : List Tranche) (t : Moment) :
    documented t (Agent.feed f xs) = Agent.feed f (documented t xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Agent.feed Agent.accepted documented at *
    cases a : Recipient.arrives f x.receipt <;> cases b : x.known.through t <;>
      simp [List.filter,a,b,ih,show (Agent.project f x).known=x.known from rfl]


theorem accounting {q r} (h : r ∈ values q) :
    r.received + given (Agent.denied q.authority (raw q)) = given (raw q) ∧
    r.proved + given (Agent.denied q.authority (documented q.asOf (raw q))) =
      given (documented q.asOf (raw q)) := by
  have z := ((Batch.member ..).mp (batch h)).2.2.2.2
  rw [←z]
  simp only [assess,wires,Agent.see,documents_feed,raw,Agent.sums,and_self]

theorem wire_iff (q y) : y ∈ seen (wires q) q.cut ↔
    ∃ x ∈ raw q, Recipient.Attained q.authority x.receipt ∧ Agent.project q.authority x=y := by
  unfold wires
  rw [Agent.see,Agent.feed_iff]; rfl

theorem address {q r x} (h : r ∈ values q) (m : x ∈ side q.file q.cut) :
    (∃ n, n ∈ visible q.notes q.asOf x) ∧
    ∀ n ∈ visible q.notes q.asOf x,
      (Recipient.Attained q.authority x.receipt ∧
        Agent.ThroughAgent q.file q.authority [n] q.asOf x ∧
        ∀ w, Recipient.routed w q.authority x.receipt [] q.cut =
          some (settle q.file.contract.units x.receipt.what.units)) ∨
      (¬Recipient.Attained q.authority x.receipt ∧ Outside q.file [n] q.asOf x) := by
  have a := ((values_iff ..).mp h).1.2.2
  obtain ⟨nonempty,each⟩ := a.2.2.2.2 x m
  refine ⟨nonempty,fun n z => ?_⟩
  rcases each n z with ⟨ok,b⟩ | outside
  · refine Or.inl ⟨ok,b,fun w => ?_⟩
    have k := Agency.route w q.authority x.receipt q.cut b.2.2.2.2.1 b.2.2.2.2.2
    rw [if_pos ((seen_iff ..).mp ((others_iff ..).mp m).1).2,a.1] at k
    exact k
  · exact Or.inr outside




theorem statutory {q r y} (h : r ∈ values q) (m : y ∈ seen (wires q) q.cut)
    (n : Nat) (pos : 0<n) (s : Share) :
    Qualifies q.file.contract y.receipt ∧ ¬Qualifies (debt q) y.receipt ∧
    (∀ c, (eventAt (claim q) y n).cause ≠ .agreement c) ∧
    (Liability.partAt (claim q) y n).atDate=y.receipt.time ∧
    (change (reduced (claim q) n) (eventAt (claim q) y n) q.asOf true=some s ↔
      y.known.through q.asOf=true ∧ s=Liability.partAt (claim q) y n) := by
  have law := Batch.statutory (claim q) y n
  have sep := Batch.noDouble ((Batch.member ..).mp (batch h)).2.1 m
  exact ⟨sep.1,sep.2,law.2.2.2.2,law.2.1,Batch.changeAt_iff (batch h) m n pos s⟩

theorem noRepeat {q r} (h : r ∈ values q) : Many.Distinct (codes (raw q)) :=
  ((values_iff ..).mp h).1.2.2.2.2.2.1



theorem sameNotes (q : Input) (ns : List Finding)
    (e : ∀ x ∈ raw q, ∀ n, n ∈ visible ns q.asOf x ↔ n ∈ visible q.notes q.asOf x) :
    values {q with notes:=ns}=values q := by
  have checks := Agent.Confirmations.sameInformation q.file q.authority ns q.notes q.cut q.asOf
    (fun x m => e x ((others_iff ..).mp m).1)
  have bound : Attached {q with notes:=ns} ↔ Attached q := by
    constructor
    · exact fun a x m n k => a x m n ((e x m n).mpr k)
    · exact fun a x m n k => a x m n ((e x m n).mp k)
  have ok : clear {q with notes:=ns}=true ↔ clear q=true := by
    rw [clear_iff,clear_iff]
    exact and_congr Iff.rfl (and_congr bound checks)
  unfold values
  simp only [ok]
  rfl

theorem repeatNotes (q : Input) : values {q with notes:=q.notes++q.notes}=values q := by
  apply sameNotes
  intro x _ n
  simp only [visible_iff,Joint.append,or_self]



theorem addNote {q : Input} (h : Cleared q) (n : Finding)
    (link : Attached {q with notes:=[n]})
    (fits : ∀ x ∈ side q.file q.cut, n ∈ visible [n] q.asOf x →
      Agent.Leg q.file q.authority [n] q.asOf x) :
    values {q with notes:=n::q.notes}=values q := by
  have cons (x z) (m : z ∈ visible (n::q.notes) q.asOf x) :
      z ∈ visible [n] q.asOf x ∨ z ∈ visible q.notes q.asOf x := by
    obtain ⟨k,id,time⟩ := (visible_iff ..).mp m
    rcases List.mem_cons.mp k with eq|old
    · exact .inl ((visible_iff ..).mpr ⟨by simp [eq],id,time⟩)
    · exact .inr ((visible_iff ..).mpr ⟨old,id,time⟩)
  have a := h.2.2
  have good : Cleared {q with notes:=n::q.notes} := by
    refine ⟨h.1,?_,a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_⟩
    · intro x m z v
      exact (cons x z v).elim (link x m z) (h.2.1 x m z)
    · intro x m
      obtain ⟨⟨z,v⟩,all⟩ := a.2.2.2.2 x m
      obtain ⟨k,id,time⟩ := (visible_iff ..).mp v
      refine ⟨⟨z,(visible_iff ..).mpr ⟨List.mem_cons_of_mem _ k,id,time⟩⟩,?_⟩
      intro w j
      rcases cons x w j with add | prev
      · have same : w=n := by simpa using ((visible_iff ..).mp add).1
        subst w
        exact fits x m add
      · exact all w prev
  rw [values,values,if_pos ((clear_iff ..).mpr good),if_pos ((clear_iff ..).mpr h)]
  rfl



def afterDebtor (q : Input) (e : Item Delivery) :=
  if clear q && decide (e.uid ∉ codes (raw q)) then
    Batch.withDirect (documents q) (claim q) (wires q) e q.cut q.asOf
  else []

theorem afterDebtor_iff (q e s) : s ∈ afterDebtor q e ↔
    Cleared q ∧ e.uid ∉ codes (raw q) ∧ Batch.Direct (claim q) (seen (wires q) q.cut) e q.cut ∧
    ∃ r ∈ values q, Batch.Net (claim q) e r s := by
  unfold afterDebtor
  split
  · next ok =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,clear_iff] at ok
    rw [Batch.direct_iff]
    simp only [values_iff,Entitled,ok.1,ok.2,not_false_eq_true,true_and]
  · next bad =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,clear_iff] at bad
    exact iff_of_false (by simp) (fun a => bad ⟨a.1,a.2.1⟩)

theorem debtorBalance {q e s} (h : s ∈ afterDebtor q e) :
    Dogma.Received (debt q) q.cut [e] e.what.units ∧ ¬Qualifies q.file.contract e ∧
    e.what.units+s.insurer.b.units+s.original.b.units=(debt q).units ∧
    (s.covered=true → s.responsible=true →
      s.insurer.b.units=min ((debt q).units-e.what.units) (given (seen (wires q) q.cut))) := by
  unfold afterDebtor at h
  split at h
  · exact Batch.directBalance h
  · cases h

end Dogma.Cession.Policy.ClaimByWire
