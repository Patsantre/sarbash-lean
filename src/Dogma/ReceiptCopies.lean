import Dogma.SingleOriginal



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
open Receipt Later

def walk (u : Relation) (a : Ledger) :=
  match u with
  | .earlier => Ordered.scan a.file [] a.entries
  | .referenceFirst => ByPosition.scan a.file [] a.entries

def HistoryFor (u : Relation) (a : Ledger) (rs : List Report) :=
  match u with
  | .earlier => Ordered.Flow a.file [] a.entries rs
  | .referenceFirst => ByPosition.Flow a.file [] a.entries rs

theorem walk_iff (u a rs) : walk u a = some rs ↔ HistoryFor u a rs := by
  cases u
  · exact Ordered.scan_iff ..
  · exact ByPosition.scan_iff ..

def audit (u : Relation) (a : Ledger) : Option Book := do
  let b ← atIssue a.file.part a.file.deal a.file.cut
  let rs ← walk u a
  if a.file.mode.part == .last && a.entries.all (consistent a b) && Many.distinct (sheetIDs a)
    then some ⟨b,rs⟩ else none

def RecordedAt (u : Relation) (a : Ledger) (x : Book) :=
  Origin a.file.part a.file.deal a.file.cut x.base ∧ HistoryFor u a x.reports ∧
  a.file.mode.part = .last ∧ (∀ e ∈ a.entries, Agrees a x.base e) ∧
  Many.Distinct (sheetIDs a)

theorem audit_iff (u a x) : audit u a = some x ↔ RecordedAt u a x := by
  simp only [audit,RecordedAt,bind,Option.bind_eq_some,←origin_iff,walk_iff,
    Defects.if_result,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,consistent_iff,
    Many.distinct_iff,Option.some.injEq,and_assoc]
  constructor
  · rintro ⟨b,k,rs,h,z,p,q,rfl⟩
    exact ⟨k,h,z,p,q⟩
  rintro ⟨k,h,z,p,q⟩
  exact ⟨_,k,_,h,z,p,q,rfl⟩

theorem changed (u a x) : verify u a=some x ↔
    RecordedAt u a x ∧ Many.Distinct (references a x.base) := by
  cases u
  · rw [verify,Ordered.check_iff]
    simp only [RecordedAt,HistoryFor,Ordered.Tracked,and_assoc]
  · rw [verify,ByPosition.check_iff]
    simp only [RecordedAt,HistoryFor,ByPosition.Tracked,and_assoc]

theorem flow {u a x} (h : RecordedAt u a x) : ByPosition.Flow a.file [] a.entries x.reports := by
  cases u
  · exact includes h.2.1
  · exact h.2.1

theorem same_number {u a x} (h : RecordedAt u a x) {e f d j}
    (m : e ∈ a.entries) (n : f ∈ a.entries)
    (p : e.papers.original = some d) (q : f.papers.original = some j) (u : j.number = d.number) :
    j = d := (h.2.2.2.1 e m d p).2.2.2 f n j q u

theorem money {u a x} (h : RecordedAt u a x) (v) :
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) ∧
    total a.entries + (status v a x).left = x.base.units := by
  have z := counted (flow h) ((origin_iff ..).mpr h.1)
  simp only [List.nil_append,volume,Nat.zero_add,Nat.zero_le,true_implies] at z
  exact ⟨(Dogma.received_iff ..).mp z.1,by simp only [status,balance,settle,z.1]; omega⟩

theorem signature {u a x e r} (h : RecordedAt u a x) (m : (e,r) ∈ a.entries.zip x.reports)
    (v : When) :
    let s := Series.context a.file e r
    (pending v a x.base e r).signed = true ↔
      (Asked s ∨ Mark s a.file.mode ∨ v = .ongoing ∧ LaterRequest s) ∧
      r.seen.signed = false ∧ ¬ Certified a x.base e := by
  obtain ⟨_,_,_,k⟩ := row (flow h) m
  have req : Required (Series.context a.file e r) a.file.mode r.duty.need := k.2.1
  simp only [pending,Series.now,openDuties,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,req.2.2.2.1,later_iff,or_assoc,and_assoc,Bool.not_eq_true']
  rw [←covered_iff]
  simp




theorem once {u a x} (ok : RecordedAt u a x)
    (pre : List (Entry × Report)) (e : Entry) (r : Report) (tail : List (Entry × Report))
    (atRow : a.entries.zip x.reports = pre ++ (e,r)::tail)
    {k} (back : r.delivered = some k) (p) (m : p ∈ tail) :
    p.2.delivered ≠ some k ∧ (p.2.mentioned = some k →
      ∃ t, r.atReply = some t ∧ p.1.paid.time.through t = true) := by
  have w := place (flow ok) pre e r tail atRow back p m
  exact ⟨w.2.2.1,w.1⟩



def read (u : Relation) (v : When) (a : Ledger) :=
  (audit u a).map (body v a)

theorem preserve {u v a z} (h : ByPosition.read u v a=some z) : read u v a=some z := by
  rw [ByPosition.read,Option.map_eq_some'] at h
  rw [read,Option.map_eq_some']
  obtain ⟨x,k,rfl⟩ := h
  exact ⟨x,(audit_iff ..).mpr ((changed ..).mp k).1,rfl⟩

theorem read_iff (u v a z) : read u v a=some z ↔
    ∃ x, RecordedAt u a x ∧ z.original=x.base ∧ total a.entries + z.left=x.base.units ∧
    (z.confirm=true ↔ Pending v a x) := by
  rw [read,Option.map_eq_some']
  constructor
  · rintro ⟨x,h,rfl⟩
    have g := (audit_iff ..).mp h
    exact ⟨x,g,rfl,(money g v).2,open_iff ..⟩
  · rintro ⟨x,g,b,t,p⟩
    have m : (body v a x).left=z.left := Nat.add_left_cancel ((money g v).2.trans t.symm)
    have c : (body v a x).confirm=z.confirm := Bool.eq_iff_iff.mpr ((open_iff ..).trans p.symm)
    have j : (body v a x).original=z.original := b.symm
    refine ⟨x,(audit_iff ..).mpr g,?_⟩
    generalize body v a x = y at m c j ⊢
    cases y; cases z
    simp_all only [Active.Status.mk.injEq,and_self]

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
