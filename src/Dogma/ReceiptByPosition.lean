import Dogma.OriginalOrdered



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
open Receipt Later

def earlierUse (r : Report) (e : Entry) :=
  r.atReply.any (fun t => e.paid.time.through t)

def remaining (r : Report) (p : Entry × Report) :=
  if earlierUse r p.1 then {p.2 with mentioned := none} else p.2

def safe (r : Report) (es : List Entry) (rs : List Report) :=
  fresh r ((es.zip rs).map (remaining r))

def Safe (r : Report) (es : List Entry) (rs : List Report) :=
  ∀ k, r.delivered = some k ∨ r.handed = some k →
    ∀ p ∈ es.zip rs, (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧
      p.1.paid.time.through t = true) ∧ p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧
        p.2.claimed ≠ some k

theorem safe_iff (r es rs) : safe r es rs = true ↔ Safe r es rs := by
  have term (k : Key) (p : Entry × Report) :
      ((remaining r p).mentioned ≠ some k ∧ (remaining r p).handed ≠ some k ∧
        (remaining r p).delivered ≠ some k ∧ (remaining r p).claimed ≠ some k) ↔
      (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧ p.1.paid.time.through t = true) ∧
        p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k := by
    cases h : r.atReply with
    | none => simp [remaining,earlierUse,h,Option.any]
    | some t => cases b : p.1.paid.time.through t <;> simp [remaining,earlierUse,h,b,Option.any]
  rw [safe,Papers.fresh_iff]
  unfold Papers.Fresh Safe
  constructor
  · intro h k u p m
    exact (term k p).mp (h k u _ (List.mem_map.mpr ⟨p,m,rfl⟩))
  intro h k u t m
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp m
  exact (term k p).mpr (h k u p b)

inductive Flow (f : File) : List (Item Delivery) → List Entry → List Report → Prop where
  | nil (xs) : Flow f xs [] []
  | cons {xs e es r rs} :
    ReadAt f xs e r → Safe r es rs → Flow f (xs ++ [e.paid]) es rs →
    Flow f xs (e::es) (r::rs)

def scan (f : File) (xs : List (Item Delivery)) : List Entry → Option (List Report)
  | [] => some []
  | e::es => do
    let r ← one f xs e
    let rr ← scan f (xs ++ [e.paid]) es
    if safe r es rr then some (r::rr) else none

theorem scan_iff (f xs es rs) : scan f xs es = some rs ↔ Flow f xs es rs := by
  constructor
  · induction es generalizing xs rs with
    | nil => simp [scan]; rintro rfl; exact .nil _
    | cons e es ih =>
      simp only [scan,bind,Option.bind_eq_some]
      rintro ⟨r,a,rr,g,k⟩
      split at k
      · next z =>
        cases k
        exact .cons ((one_iff ..).mp a) ((safe_iff ..).mp z) ((ih _ _) g)
      · contradiction
  · intro h
    induction h with
    | nil => rfl
    | cons h p _ ih => simp [scan,(one_iff ..).mpr h,(safe_iff ..).mpr p,ih]



theorem includes {f xs es rs} (h : Ordered.Flow f xs es rs) :
    Flow f xs es rs := by
  induction h with
  | nil => exact .nil _
  | cons a b _ ih =>
    refine .cons a (fun k u p hp => ?_) ih
    obtain ⟨d,w⟩ := b k u p hp
    refine ⟨fun g => ?_,w⟩
    obtain ⟨t,s,e⟩ := d g
    refine ⟨t,s,?_⟩
    simp only [Moment.through_iff,Moment.earlier,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e ⊢
    omega

theorem counted {f xs es rs b} (h : Flow f xs es rs)
    (base : atIssue f.part f.deal f.cut = some b) :
    volume b f.cut (xs ++ es.map Entry.paid) = volume b f.cut xs + total es ∧
    (volume b f.cut xs ≤ b.units →
      volume b f.cut xs + total es ≤ b.units) := by
  induction h with
  | nil => simp [total]
  | @cons xs e es r _rs a _ _ ih =>
    have k := a.1
    have eq := Option.some.inj (((origin_iff ..).mpr k.1).symm.trans base)
    have ok := k.2.1.2 e.paid (includesLast (history f xs e))
    have step := volume_last b f.cut xs e.paid (eq ▸ ok.1) ok.2.1
    have bound := k.2.2.2.1
    obtain ⟨n,v,bal⟩ := k.2.2.1
    have z := reduced _ _ _ ((inspect_iff ..).mpr k)
    have same : volume b f.cut xs = n := by rw [←eq]; exact (Dogma.received_iff ..).mpr v
    have sum : r.duty.state.prior.credited + r.duty.state.prior.openAmount = b.units :=
      eq ▸ bal.1
    have paid : r.duty.state.prior.credited + r.duty.state.prior.extra = n := bal.2.1
    change e.paid.what.units ≤ r.duty.state.prior.openAmount at bound
    have small : volume b f.cut (xs ++ [e.paid]) ≤ b.units := by omega
    rw [List.map_cons,←List.singleton_append,←List.append_assoc,total]
    exact ⟨by rw [ih.1,step,Nat.add_assoc],fun _ => by have := ih.2 small; omega⟩

theorem row {f xs es rs e r} (h : Flow f xs es rs) (m : (e,r) ∈ es.zip rs) :
    e ∈ es ∧ r ∈ rs ∧ ∃ ys, ReadAt f ys e r := by
  induction h with
  | nil => cases m
  | cons a _ _ ih =>
    rcases List.mem_cons.mp m with k|k
    · cases k; exact ⟨.head _,.head _,_,a⟩
    · obtain ⟨i,j,v⟩ := ih k
      exact ⟨.tail _ i,.tail _ j,v⟩

theorem paired {f xs es rs e} (h : Flow f xs es rs) (m : e ∈ es) :
    ∃ r, (e,r) ∈ es.zip rs := by
  induction h with
  | nil => cases m
  | cons _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,.head _⟩
    · obtain ⟨r,t⟩ := ih k; exact ⟨r,.tail _ t⟩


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



theorem old {a x} (h : Ordered.check a = some x) : check a = some x := by
  obtain ⟨b,w,d⟩ := (Ordered.check_iff ..).mp h
  exact (check_iff ..).mpr ⟨b,includes w,d⟩

theorem place {f xs es rs} (h : Flow f xs es rs)
    (pre : List (Entry × Report)) (e : Entry) (r : Report) (tail : List (Entry × Report))
    (atRow : es.zip rs = pre ++ (e,r)::tail)
    {k} (back : r.delivered = some k) (p) (m : p ∈ tail) :
    (p.2.mentioned = some k → ∃ t, r.atReply = some t ∧ p.1.paid.time.through t = true) ∧
     p.2.handed ≠ some k ∧ p.2.delivered ≠ some k ∧ p.2.claimed ≠ some k := by
  induction h generalizing pre with
  | nil =>
    cases pre <;> cases atRow
  | cons _ s _ ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append,List.zip_cons_cons,List.cons.injEq,Prod.mk.injEq] at atRow
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := atRow
      exact s _ (.inl back) p m
    | cons u us =>
      exact ih us (List.cons.inj atRow).2


theorem once {a x} (ok : check a = some x)
    (pre : List (Entry × Report)) (e : Entry) (r : Report) (tail : List (Entry × Report))
    (atRow : a.entries.zip x.reports = pre ++ (e,r)::tail)
    {k} (back : r.delivered = some k) (p) (m : p ∈ tail) :
    p.2.delivered ≠ some k ∧ (p.2.mentioned = some k →
      ∃ t, r.atReply = some t ∧ p.1.paid.time.through t = true) := by
  have w := place ((check_iff ..).mp ok).2.1 pre e r tail atRow back p m
  exact ⟨w.2.2.1,w.1⟩


end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
