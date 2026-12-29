import Dogma.ClaimByWireLaw




set_option autoImplicit false
namespace Dogma.Cession.Policy.ClaimByWire
open Insurance Insurance.Batch Insurance.Batch.Payee
open Liability (given codes)

def pendingLine (q : Input) (x : Tranche) :=
  Liability.linked (claim q) (Agent.project q.authority x) &&
  x.receipt.what.giver != x.receipt.what.recipient &&
  (visible q.notes q.asOf x).all fun n =>
    n.agency == .unknown || Agent.line q.file q.authority [n] q.asOf x

def PendingLine (q : Input) (x : Tranche) :=
  Liability.Received (claim q) (Agent.project q.authority x) ∧
  x.receipt.what.giver ≠ x.receipt.what.recipient ∧
  ∀ n ∈ visible q.notes q.asOf x, n.agency=.unknown ∨ Agent.Leg q.file q.authority [n] q.asOf x

theorem pendingLine_iff (q x) : pendingLine q x=true ↔ PendingLine q x := by
  simp only [pendingLine,PendingLine,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    bne_iff_ne,Liability.linked_iff,List.all_eq_true,Agent.line_iff,and_assoc]




def partialOK (q : Input) :=
  titleOK q && checkLinks q && q.authority.bond == q.file.contract &&
  q.authority.transfers.isEmpty && chronological (times (raw q)) && Many.distinct (codes (raw q)) &&
  (side q.file q.cut).all (pendingLine q) && q.cut.through q.asOf &&
  Batch.ready (documents q) (claim q) (seen (wires q) q.cut) q.cut

def Plausible (q : Input) :=
  Established q ∧ Attached q ∧ q.authority.bond=q.file.contract ∧ q.authority.transfers=[] ∧
  Ordered (times (raw q)) ∧ Many.Distinct (codes (raw q)) ∧
  (∀ x ∈ side q.file q.cut, PendingLine q x) ∧
  ∃ r, Batch.Allowed (documents q) (claim q) (wires q) q.cut q.asOf r

theorem partialOK_iff (q) : partialOK q=true ↔ Plausible q := by
  have nil (xs : List Recipient.Substitution) : xs.isEmpty=true ↔ xs=[] := by
    cases xs <;> simp [List.isEmpty]
  simp only [partialOK,Plausible,Bool.and_eq_true,titleOK_iff,checkLinks_iff,
    beq_iff_eq,nil,chronological_iff,Many.distinct_iff,List.all_eq_true,pendingLine_iff,
    Batch.ready_iff,← Batch.answers_iff,Batch.possible_iff,and_assoc]

theorem complete_possible {q r} (h : r ∈ values q) : Plausible q := by
  obtain ⟨⟨est,bound,a⟩,k⟩ := (values_iff ..).mp h
  refine ⟨est,bound,a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_,r,k⟩
  intro x m
  obtain ⟨⟨n,v⟩,all⟩ := a.2.2.2.2 x m
  have b := a.1
  have body : Liability.Received (claim q) (Agent.project q.authority x) ∧
      x.receipt.what.giver ≠ x.receipt.what.recipient := by
    rcases all n v with ⟨_,event,time,date,_,addr,proper⟩ | ⟨_,out⟩
    · rw [b] at proper
      exact ⟨⟨event.symm,proper,time,date⟩,addr.2.2.1⟩
    · obtain ⟨ev,deal,key,giver,diff,_,obj,pos,time,date,_⟩ := out
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,act,_⟩ := k.2.1.1.1.2.1
      change q.file.contract.conduct=.doAct at act
      have ok : Qualifies q.file.contract (Agent.project q.authority x).receipt := by
        rw [←Dogma.direct_iff]
        simp [Bond.direct,Agent.project,Agency.asCreditor,b,act,deal,key,giver,obj,
          pos]
      exact ⟨⟨ev.symm,ok,time,date⟩,by rw [giver]; exact Ne.symm diff⟩
  exact ⟨body.1,body.2,fun z j => Or.inr (all z j)⟩

def receipts (q : Input) := (documented q.asOf (raw q)).map Tranche.receipt



def directFloor (q : Input) : Option Nat :=
  if partialOK q then
    some (if q.file.applicable == .yes && q.file.proof.responsible == .yes then
      min (debt q).units (volume q.file.contract q.cut (receipts q)) else 0)
  else none

theorem directFloor_iff (q n) : directFloor q=some n ↔
    Plausible q ∧ ∃ d, Dogma.Received q.file.contract q.cut (receipts q) d ∧
      n=(if q.file.applicable=.yes ∧ q.file.proof.responsible=.yes then min (debt q).units d else 0) := by
  simp only [directFloor,←Dogma.received_iff,←partialOK_iff,Bool.and_eq_true,beq_iff_eq]
  cases partialOK q <;> simp [eq_comm]

theorem directFloor_exists (q) : (∃ n, directFloor q=some n) ↔ Plausible q := by
  rw [←partialOK_iff]
  unfold directFloor
  cases partialOK q <;> simp



theorem direct_le (f : Recipient.File) (xs : List Tranche) (u : Moment) :
    volume f.bond u (xs.map Tranche.receipt) ≤ given (Agent.feed f xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold Agent.feed Agent.accepted at *
    rw [List.map_cons,volume,List.filter_cons]
    split
    · next pay =>
      have reached := (Recipient.arrives_iff ..).mpr
        (Or.inl ((Dogma.direct_iff ..).mp pay.2).2.2.1.2.1.symm :
          Recipient.Attained f x.receipt)
      rw [if_pos reached,List.map_cons,given]
      exact Nat.add_le_add_left ih _
    · rw [Nat.zero_add]
      split
      · rw [List.map_cons,given]; exact Nat.le_trans ih (Nat.le_add_left ..)
      · exact ih

theorem documented_mono (b : Bond) (xs : List Tranche) (u : Moment) {t t' : Moment}
    (h : t.through t'=true) :
    volume b u ((documented t xs).map Tranche.receipt) ≤
      volume b u ((documented t' xs).map Tranche.receipt) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold documented at *
    have via (a : x.known.through t=true) : x.known.through t'=true := by
      simp only [Moment.through_iff] at *
      omega
    cases l : x.known.through t <;> cases r : x.known.through t'
    · simpa only [List.filter_cons,l,r,Bool.false_eq_true,if_false] using ih
    · simp only [List.filter_cons,l,r,Bool.false_eq_true,if_false,if_true,List.map_cons,volume]
      exact Nat.le_trans ih (Nat.le_add_left ..)
    · rw [via l] at r; contradiction
    · simp only [List.filter_cons,l,r,if_true,List.map_cons,volume]
      exact Nat.add_le_add_left ih _



theorem lower {q n t} (h : directFloor q=some n) {f : Recipient.File} (b : f.bond=q.file.contract)
    (later : q.asOf.through t=true) {r} (k : Batch.Allowed (documents q) (claim q) (Agent.feed f q.file.disbursements)
      q.cut t r) :
    n ≤ r.supported.credited ∧ r.supported.credited ≤ r.insurer.b.units := by
  obtain ⟨_,d,received,eq⟩ := (directFloor_iff ..).mp h
  have m := (Batch.answers_iff ..).mpr k
  obtain ⟨_,_,s,_,g,_⟩ := Batch.limits m
  refine ⟨?_,by rw [g]; exact s⟩
  rw [eq]
  split
  · next ok =>
    obtain ⟨_,_,a,c,z⟩ := (Batch.member ..).mp m
    change q.file.applicable.allows r.covered=true at a
    change q.file.proof.responsible.allows r.responsible=true at c
    rw [ok.1] at a
    rw [ok.2] at c
    change r.covered=true at a
    change r.responsible=true at c
    have le := Nat.le_trans (documented_mono f.bond (raw q) q.cut later)
      (direct_le f (documented t (raw q)) q.cut)
    rw [b] at le
    rw [←Dogma.received_iff] at received
    rw [←z,Agent.see,documents_feed,a,c,←received]
    change min (debt q).units _ ≤ min (debt q).units _
    unfold receipts
    unfold raw at *
    simp only [Bool.and_self,if_true]
    omega
  · exact Nat.zero_le _



theorem everyResolution {q n} (h : directFloor q=some n)
    (f : Recipient.File) (ns : List Finding) (t : Moment) (later : q.asOf.through t=true) {r}
    (m : r ∈ values {q with authority:=f,notes:=ns,asOf:=t}) :
    n ≤ r.supported.credited ∧ r.supported.credited ≤ r.insurer.b.units := by
  obtain ⟨c,a⟩ := (values_iff ..).mp m
  exact lower h (f:=f) c.2.2.1 later a



theorem witness {q n} (h : directFloor q=some n) :
    ∃ r, Batch.Allowed (documents q) (claim q) (wires q) q.cut q.asOf r ∧
      n ≤ r.supported.credited ∧ r.supported.credited ≤ r.insurer.b.units := by
  obtain ⟨p,_⟩ := (directFloor_iff ..).mp h
  obtain ⟨r,k⟩ := p.2.2.2.2.2.2.2
  exact ⟨r,k,lower h (f:=q.authority) p.2.2.1 (by simp [Moment.through_iff]) k⟩



theorem twoPayments {q r x y} (m : r ∈ values q) (rows : raw q=[x,y])
    (first : x.receipt.what.recipient=q.file.contract.creditor)
    (cover : q.file.applicable=.yes) (resp : q.file.proof.responsible=.yes) :
    let n := (debt q).units
    let d := x.receipt.what.units
    let s := y.receipt.what.units
    r.insurer.b.units = min n (d + if Recipient.arrives q.authority y.receipt then s else 0) ∧
    (r.insurer.b.units=min n d ∨ r.insurer.b.units=min n (d+s)) := by
  have same := ((values_iff ..).mp m).1.2.2.1
  obtain ⟨_,_,a,c,z⟩ := (Batch.member ..).mp (batch m)
  change q.file.applicable.allows r.covered=true at a
  change q.file.proof.responsible.allows r.responsible=true at c
  rw [cover] at a
  rw [resp] at c
  change r.covered=true at a
  change r.responsible=true at c
  have inc := (Recipient.arrives_iff ..).mpr
    (Or.inl (first.trans (congrArg Bond.creditor same.symm)) :
      Recipient.Attained q.authority x.receipt)
  rw [←z]
  unfold wires
  rw [Agent.see,show seen q.file.disbursements q.cut=[x,y] from rows,a,c]
  cases h : Recipient.arrives q.authority y.receipt <;>
    simp [Agent.feed,Agent.accepted,List.filter,h,inc,assess,acquire,claim,
      Dogma.One.Injury.Title.exposure,Dogma.One.Injury.Title.right,settle,
      given,Agent.project,Agency.asCreditor]

structure Report where
  payments : List Tranche
  indirect : List (Tranche × Agent.Confirmations.Status)
  floorByDirect : Option Nat
  results : List Batch.Result

def read (q : Input) : Report :=
  ⟨raw q,(side q.file q.cut).map fun x =>
    (x,Agent.Confirmations.explain q.file q.authority q.notes q.asOf x),
    directFloor q,values q⟩

theorem report_iff (q n r) :
    ((read q).floorByDirect=some n ∧ r ∈ (read q).results) ↔
    Entitled q r ∧ ∃ d, Dogma.Received q.file.contract q.cut (receipts q) d ∧
      n=(if q.file.applicable=.yes ∧ q.file.proof.responsible=.yes then min (debt q).units d else 0) := by
  simp only [read,directFloor_iff,values_iff]
  exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨complete_possible ((values_iff ..).mpr a.1),a.2⟩,a.1⟩⟩

end Dogma.Cession.Policy.ClaimByWire
