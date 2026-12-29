import Dogma.LaterReceiptsRefusal





set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack
open Receipt Later

def sheetIDs (a : Ledger) :=
  (a.sheets.filter fun s => s.time.through a.file.cut).map Sheet.number

def linked (a : Ledger) (d : DebtPaper) :=
  decide (d.number ∉ sheetIDs a) && a.entries.all fun e =>
    e.papers.original.all fun (p : DebtPaper) => p.number != d.number || p == d

def Stable (a : Ledger) (d : DebtPaper) :=
  d.number ∉ sheetIDs a ∧
  ∀ e ∈ a.entries, ∀ p, e.papers.original = some p → p.number = d.number → p = d

theorem linked_iff (a d) : linked a d = true ↔ Stable a d := by
  have term (e : Entry) :
      e.papers.original.all (fun (p : DebtPaper) => p.number != d.number || p == d) = true ↔
        ∀ p, e.papers.original = some p → p.number = d.number → p = d := by
    cases e.papers.original with
    | none => simp [Option.all]
    | some p => by_cases q : p.number = d.number <;> simp [q,Option.all]
  simp only [linked,Stable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,term]

def consistent (a : Ledger) (b : Bond) (e : Entry) :=
  e.papers.original.all fun (d : DebtPaper) =>
    a.file.deal.issue.time.through d.atTime && relates b d e.paid.time && linked a d

def Agrees (a : Ledger) (b : Bond) (e : Entry) :=
  ∀ d, e.papers.original = some d → a.file.deal.issue.time.through d.atTime = true ∧
    Issued b d e.paid.time ∧ Stable a d

theorem consistent_iff (a b e) : consistent a b e = true ↔ Agrees a b e := by
  unfold consistent Agrees
  cases e.papers.original <;> simp [Option.all,issued_iff,linked_iff,and_assoc]

def check (a : Ledger) : Option Book := do
  let b ← atIssue a.file.part a.file.deal a.file.cut
  let rs ← scan a.file [] a.entries
  if a.file.mode.part == .last && a.entries.all (consistent a b) &&
     Many.distinct (sheetIDs a) && Many.distinct (references a b) then
    some ⟨b,rs⟩
  else none

def Tracked (a : Ledger) (x : Book) :=
  Origin a.file.part a.file.deal a.file.cut x.base ∧ Flow a.file [] a.entries x.reports ∧
  a.file.mode.part = .last ∧ (∀ e ∈ a.entries, Agrees a x.base e) ∧
  Many.Distinct (sheetIDs a) ∧ Many.Distinct (references a x.base)

theorem check_iff (a x) : check a = some x ↔ Tracked a x := by
  simp only [check,Tracked,bind,Option.bind_eq_some,←origin_iff,←scan_iff,
    Defects.if_result,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,consistent_iff,
    Many.distinct_iff,Option.some.injEq,and_assoc]
  constructor
  · rintro ⟨b,k,rs,h,z,p,q,r,rfl⟩
    exact ⟨k,h,z,p,q,r⟩
  rintro ⟨k,h,z,p,q,r⟩
  exact ⟨_,k,_,h,z,p,q,r,rfl⟩

theorem same_number {a x} (h : Tracked a x) {e f d j}
    (m : e ∈ a.entries) (n : f ∈ a.entries)
    (p : e.papers.original = some d) (q : f.papers.original = some j) (u : j.number = d.number) :
    j = d := (h.2.2.2.1 e m d p).2.2.2 f n j q u

theorem money {a x} (h : Tracked a x) (v) :
    Received x.base a.file.cut (a.entries.map Entry.paid) (total a.entries) ∧
    total a.entries + (status v a x).left = x.base.units := by
  have z := counted h.2.1 ((origin_iff ..).mpr h.1)
  simp only [List.nil_append,volume,Nat.zero_add,Nat.zero_le,true_implies] at z
  exact ⟨(Dogma.received_iff ..).mp z.1,by simp only [status,balance,settle,z.1]; omega⟩

theorem signature {a x e r} (h : Tracked a x) (m : (e,r) ∈ a.entries.zip x.reports)
    (v : When) :
    let s := Series.context a.file e r
    (pending v a x.base e r).signed = true ↔
      (Asked s ∨ Mark s a.file.mode ∨ v = .ongoing ∧ LaterRequest s) ∧
      r.seen.signed = false ∧ ¬ Certified a x.base e := by
  obtain ⟨_,_,_,k⟩ := row h.2.1 m
  have req : Required (Series.context a.file e r) a.file.mode r.duty.need := k.2.1
  simp only [pending,Series.now,openDuties,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,req.2.2.2.1,later_iff,or_assoc,and_assoc,Bool.not_eq_true']
  rw [←covered_iff]
  simp

theorem after_return {a x} (h : Tracked a x) (pre r rr k)
    (atRow : x.reports = pre ++ r::rr) (back : r.delivered = some k) :
    ∀ z ∈ rr, z.mentioned ≠ some k ∧ z.handed ≠ some k ∧
      z.delivered ≠ some k ∧ z.claimed ≠ some k := by
  have u := unused h.2.1
  rw [atRow] at u
  clear atRow
  induction pre with
  | nil => exact u.1 k (.inl back)
  | cons _ _ ih => exact ih u.2

theorem same_book {a x y} (h : check a = some x) (k : register a = some y) : x = y := by
  obtain ⟨p,q,_⟩ := (check_iff ..).mp h
  obtain ⟨⟨g,t,_⟩,_⟩ := (register_iff ..).mp k
  have a1 := Option.some.inj (((origin_iff ..).mpr p).symm.trans ((origin_iff ..).mpr g))
  have a2 := Option.some.inj (((scan_iff ..).mpr q).symm.trans ((scan_iff ..).mpr t))
  cases x; cases y
  simp_all only [Book.mk.injEq,and_self]

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack
