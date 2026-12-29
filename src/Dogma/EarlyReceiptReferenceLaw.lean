import Dogma.EarlyReceiptReference



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
open Receipt Later

private def withoutAnswer (e : Entry) := {e with answer := none}

private theorem cashProjection {f xs es rs} (h : Rows f xs es rs) :
    ∃ rr, LaterReceipts.Flow f xs (es.map withoutAnswer) rr := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | @cons ys e es r _rs a _ ih =>
    obtain ⟨rr,g⟩ := ih
    let q := describe (history f ys e) (withoutAnswer e) r.duty
    have hq : ReadAt f ys (withoutAnswer e) q := ⟨a.1,a.2.1,a.2.2.1,rfl⟩
    have freshQ : Fresh q rr := by
      intro k hk
      change (none : Option Key) = some k ∨ (none : Option Key) = some k at hk
      cases hk <;> contradiction
    exact ⟨q::rr,.cons hq freshQ g⟩

theorem accounting {u cs a x} (h : Admissible u cs a x) :
    Trace.Admissible (a.file.deal.issue :: a.entries.map Entry.paid) ∧
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) ∧
    total a.entries + (balance x.base a.file.cut (a.entries.map Entry.paid)).openAmount =
      x.base.units := by
  obtain ⟨rr,flow⟩ := cashProjection h.2.1
  have paid (es : List Entry) : (es.map withoutAnswer).map Entry.paid = es.map Entry.paid := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,ih]; rfl
  have sum (es : List Entry) : total (es.map withoutAnswer) = total es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,total,ih]; rfl
  have t := timeline flow (.cons _ _ .nil (by simp))
  have k := LaterReceipts.counted flow ((origin_iff ..).mpr h.1)
  simp only [List.nil_append,paid,sum,volume,Nat.zero_add,Nat.zero_le,true_implies] at t k
  exact ⟨t,(Dogma.received_iff ..).mp k.1,by simp only [balance,settle,k.1]; omega⟩

theorem unique {u cs a x} (h : Admissible u cs a x) {e g : Entry}
    (m : e ∈ a.entries) (n : g ∈ a.entries) (key : e.paid.uid = g.paid.uid) :
    e.paid = g.paid :=
  Trace.unique_id (accounting h).1 (.tail _ (List.mem_map.mpr ⟨e,m,rfl⟩))
    (.tail _ (List.mem_map.mpr ⟨g,n,rfl⟩)) key

theorem base_eq {u cs a x} (h : Admissible u cs a x) {p : Row}
    (m : p ∈ a.entries.zip x.reports) : p.2.duty.state.base = x.base := by
  obtain ⟨_,_,w⟩ := row h.2.1 m
  exact Option.some.inj (((origin_iff ..).mpr w.1.1).symm.trans ((origin_iff ..).mpr h.1))



theorem authority {u cs a x} (h : Admissible u cs a x) {p : Row}
    (m : p ∈ a.entries.zip x.reports) {k t} (c : Cited u cs a.file p k t) :
    p.2.duty.additional.isSome = true ∧ p.2.duty.need.signed = true ∧
    ∃ q d, p.1.papers.request = some q ∧ p.1.papers.original = some d ∧
      q.debt = x.base.key ∧ q.event = p.1.paid.uid ∧
      q.sender = x.base.debtor ∧ q.recipient = x.base.creditor ∧
      a.file.deal.issue.time.through d.atTime = true ∧ d.number = k ∧ Issued x.base d q.whenAt ∧
      q.whenAt.through p.1.paid.time = true ∧ precedes u q.whenAt t = true := by
  obtain ⟨mem,ys,w⟩ := row h.2.1 m
  obtain ⟨_,_,q,d,ask,doc,debt,event,sender,recipient,start,byPay,num,issued,time⟩ := c
  have tm : Timely (history a.file ys p.1) p.2.duty.state p.1.papers :=
    ⟨q,ask,start,debt,event,sender,recipient,byPay⟩
  have supp := (supporting _ _ _ _ _ ((review_iff ..).mpr
    ⟨w.1,w.2.1,w.2.2.1⟩)).mpr tm
  have sign := w.2.1.2.2.2.1.mpr (.inl ((Receipt.request_iff ..).mp ((History.timely_iff ..).mpr tm)))
  rw [base_eq h m] at debt sender recipient issued
  exact ⟨supp,sign,q,d,ask,doc,debt,event,sender,recipient,
    (h.2.2.2.2.1 _ mem d doc).1,num,issued,byPay,time⟩

theorem physical_iff {u cs a x} (h : Admissible u cs a x) {p : Row}
    (m : p ∈ a.entries.zip x.reports) (k : Key) :
    let s := Series.context a.file p.1 p.2
    p.2.delivered = some k ↔ ∃ r, visible a.file.cut p.1 = some r ∧
      r.address.sender = x.base.creditor ∧ r.address.recipient = x.base.debtor ∧
      p.1.paid.time.through r.address.whenAt = true ∧ r.address.whenAt.through a.file.cut = true ∧
      Returned s r ∧ ∃ d, s.paper = some d ∧ d.number = k := by
  obtain ⟨_,ys,w⟩ := row h.2.1 m
  rw [seenDelivery _ ys _ _ _ ((one_iff ..).mpr w)]
  simp only [Papers.received_iff]
  rw [← base_eq h m]
  rfl

theorem individual_iff {u cs a x} (h : Admissible u cs a x) {p : Row}
    (m : p ∈ a.entries.zip x.reports) :
    let s := Series.context a.file p.1 p.2
    p.2.seen.signed = true ↔ ∃ r, visible a.file.cut p.1 = some r ∧ Directed s r.address ∧
      (r.separate = some p.1.paid.what.units ∨
        Returned s r ∧ ∃ z, r.returned = some z ∧ z.written = some p.1.paid.what.units) := by
  obtain ⟨_,ys,w⟩ := row h.2.1 m
  let s := Series.context a.file p.1 p.2
  have eq : p.2.seen = ((visible a.file.cut p.1).map (fulfilled s)).getD ⟨false,false,false⟩ :=
    congrArg Report.seen w.2.2.2.symm
  dsimp only
  rw [eq]
  change _ ↔ ∃ r, visible a.file.cut p.1 = some r ∧ Directed s r.address ∧
    (r.separate = some s.transfer.what.units ∨
      Returned s r ∧ ∃ z, r.returned = some z ∧ z.written = some s.transfer.what.units)
  cases visible a.file.cut p.1 <;> simp [Receipt.signed_iff]


theorem duty {u cs a x} (h : Admissible u cs a x) {e r}
    (m : (e,r) ∈ a.entries.zip x.reports) (v : When) :
    let s := Series.context a.file e r
    let n := remainingNeed v a x e r
    (n.signed = true ↔ (Asked s ∨ Mark s a.file.mode ∨ v = .ongoing ∧ LaterRequest s) ∧
      r.seen.signed = false ∧ ¬ Certified a x.base e) ∧
    (n.original = true ↔ Applies s a.file.mode ∧ s.canReturn = true ∧
      r.delivered = none ∧ ¬ Delivered x r) ∧
    (n.lossMark = true ↔ (Mark s a.file.mode ∨
      v = .ongoing ∧ LaterRequest s ∧ Applies s a.file.mode ∧ s.canReturn = false) ∧
      r.seen.lossMark = false) := by
  obtain ⟨_,_,w⟩ := row h.2.1 m
  have req : Required (Series.context a.file e r) a.file.mode r.duty.need := w.2.1
  have orig := (separate v a x e r).2.2
  rw [req.2.2.2.2.1,and_assoc] at orig
  refine ⟨?_,orig,?_⟩
  · simp only [remainingNeed,pending,Series.now,openDuties,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,req.2.2.2.1,later_iff,or_assoc,and_assoc,Bool.not_eq_true']
    rw [←covered_iff]
    simp
  · simp only [remainingNeed,pending,Series.now,openDuties,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,req.2.2.2.2.2,later_iff,related_iff,and_assoc,Bool.not_eq_true']

theorem noDouble {u cs a x} (h : Admissible u cs a x) (v : When) :
    let yes := Copies.withProof a x.base a.entries
    let missing := Copies.withoutProof a x.base a.entries
    total yes + total missing + (body v a x).left = x.base.units ∧
    total yes ≤ total a.entries ∧
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) :=
  ⟨by rw [Copies.partition]; exact (accounting h).2.2,
    Nat.le.intro (Copies.partition ..),(accounting h).2.1⟩



def summary (v : When) (a : Ledger) (x : Book) :=
  (body v a x, total (Copies.withProof a x.base a.entries),
    total (Copies.withoutProof a x.base a.entries),
    (a.entries.zip x.reports).map fun p => remainingNeed v a x p.1 p.2)

def inspect (u : Relation) (cs : Citations) (v : When) (a : Ledger) :=
  (audit u cs a).map (summary v a)

def read (u : Relation) (cs : Citations) (v : When) (a : Ledger) :=
  (audit u cs a).map (body v a)

theorem status_iff {u cs a x} (h : Admissible u cs a x) (v : When) (s : Active.Status) :
    body v a x = s ↔ s.original = x.base ∧ total a.entries + s.left = x.base.units ∧
      (s.confirm = true ↔ Pending v a x) := by
  constructor
  · rintro rfl
    exact ⟨rfl,(accounting h).2.2,open_iff ..⟩
  · rintro ⟨base,sum,p⟩
    have left : (body v a x).left = s.left := Nat.add_left_cancel ((accounting h).2.2.trans sum.symm)
    have conf : (body v a x).confirm = s.confirm := Bool.eq_iff_iff.mpr ((open_iff ..).trans p.symm)
    have bond : (body v a x).original = s.original := base.symm
    generalize body v a x = z at left conf bond ⊢
    cases z; cases s
    exact Active.Status.mk.injEq .. |>.mpr ⟨bond,left,conf⟩

theorem read_iff (u cs v a s) : read u cs v a = some s ↔
    ∃ x, Admissible u cs a x ∧ s.original = x.base ∧ total a.entries + s.left = x.base.units ∧
      (s.confirm = true ↔ Pending v a x) := by
  simp only [read,Option.map_eq_some',audit_iff]
  exact exists_congr fun _ => and_congr_right fun h => status_iff h v s

theorem inspect_iff (u cs v a s n m needs) : inspect u cs v a = some (s,n,m,needs) ↔
    ∃ x, Admissible u cs a x ∧ s.original = x.base ∧ total a.entries + s.left = x.base.units ∧
      (s.confirm = true ↔ Pending v a x) ∧
      n = total (Copies.withProof a x.base a.entries) ∧ n + m = total a.entries ∧
      needs = (a.entries.zip x.reports).map (fun p => remainingNeed v a x p.1 p.2) := by
  simp only [inspect,Option.map_eq_some',audit_iff,summary,Prod.mk.injEq]
  constructor
  · rintro ⟨x,h,rfl,rfl,rfl,rfl⟩
    exact ⟨x,h,rfl,(accounting h).2.2,open_iff ..,rfl,Copies.partition ..,rfl⟩
  · rintro ⟨x,h,b,l,c,rfl,w,rfl⟩
    exact ⟨x,h,(status_iff h ..).mpr ⟨b,l,c⟩,rfl,
      Nat.add_left_cancel ((Copies.partition ..).trans w.symm),rfl⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
