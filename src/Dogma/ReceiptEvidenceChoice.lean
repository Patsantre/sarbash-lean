import Dogma.ReceiptEvidence



set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.ReceiptEvidence
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases RefundDoubt RefundDoubt.Other RefundDoubt.Other.Linked

structure Witness (mode : Linked.Mode) (v : Bases.Reading) (k : Request) (s : Packet)
    (q : Question) (c : RefundDoubt.Case) : Prop where
  ready : Ready .separate k s q c.sheet
  coherent : SecondLook.Coherent k c.sheet.book
  letters : Admissible s c.mail
  allowed : LocalReasons.Allowed mode v k s q c.sheet c.mail c.costs

variable {mode : Linked.Mode} {v : Bases.Reading} {i k : Request}
  {f : NoticeLedger.File} {s : Packet} {q : Question} {c : RefundDoubt.Case}
  {x : Cell} {z : List RefundDoubt.Position}

theorem every (h : run mode v i f q = some z) {b ys xs}
    (r : Ready .separate (NoticeLog.complete i f.raw q) f.raw q b)
    (a : Admissible f.raw ys) (p : IndependentFacts.Possible v f.raw q b ys xs) :
    Witness mode v (NoticeLog.complete i f.raw q) f.raw q ⟨b,ys,xs⟩ ∧
      Other.table f.raw q ⟨b,ys,xs⟩ = z := by
  obtain ⟨_,_,_,b',w,j,_,all⟩ := (run_iff ..).mp h
  obtain rfl := IndependentFacts.sameFrame w r
  have result := (all ys a).2 xs p
  exact ⟨⟨r,j,a,result.1⟩,result.2⟩

theorem existsCase (h : run mode v i f q = some z) :
    ∃ c, Witness mode v (NoticeLog.complete i f.raw q) f.raw q c ∧
      Other.table f.raw q c = z := by
  obtain ⟨_,_,_,b,r,_,⟨ys,a⟩,all⟩ := (run_iff ..).mp h
  obtain ⟨xs,p⟩ := (all ys a).1
  exact ⟨_,every h r a p⟩

theorem Witness.series (w : Witness mode v k s q c) :
    PathOK v s q c.sheet.book (digest s.asOf c.mail) c.costs := w.allowed.1

theorem Witness.valid (w : Witness mode v k s q c) (j : x ∈ c.costs) :
    Bases.Valid v s q (digest s.asOf c.mail) x := by
  obtain ⟨_,_,_,joint⟩ := w.series
  exact localValid _ _ _ _ _ joint x j

theorem route_iff (w : Witness mode v k s q c) (j : x ∈ c.costs) (p : Path) :
    p ∈ RefundDoubt.routes s q c x ↔
      ∀ y ∈ RefundDoubt.group q c x, Entitled v s q c.mail y p := by
  obtain ⟨mem,sub⟩ := grouped q j
  have ne : RefundDoubt.group q c x ≠ [] := by intro e; rw [e] at mem; contradiction
  rw [RefundDoubt.routes,ways_iff,and_iff_right ne]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro m
  obtain ⟨r,g⟩ := criteria w.letters (w.valid (sub y m))
  unfold Can Entitled
  rw [r,g]

theorem position_iff (w : Witness mode v k s q c) (j : x ∈ c.costs)
    (a : RefundDoubt.Position) :
    position s q c x = a ↔ Matches v s q c x a := by
  have le := (once (w.valid j)).1
  rw [Matches,←route_iff w j,←route_iff w j]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,Nat.add_sub_of_le le,by simp [position],by simp [position]⟩
  · obtain ⟨_,_,_,_,_,_,_⟩ := a
    rintro ⟨rfl,rfl,rfl,rfl,bal,r,g⟩
    simp only [position,RefundDoubt.Position.mk.injEq]
    exact ⟨rfl,rfl,rfl,rfl,by simp only [RefundDoubt.Case.line]; dsimp only at bal; rw [←bal,Nat.add_sub_cancel_left],
      Bool.eq_iff_iff.mpr (by simpa using r.symm),
      Bool.eq_iff_iff.mpr (by simpa using g.symm)⟩


inductive Rows (v : Bases.Reading) (s : Packet) (q : Question) (c : RefundDoubt.Case) :
    List Cell → List RefundDoubt.Position → Prop where
  | nil : Rows v s q c [] []
  | cons {a x xs ys} : Matches v s q c x a → Rows v s q c xs ys →
      Rows v s q c (x::xs) (a::ys)

theorem rows_iff (w : Witness mode v k s q c) :
    Other.table s q c = z ↔ Rows v s q c c.costs z := by
  suffices ∀ xs, (∀ x ∈ xs, x ∈ c.costs) →
      (xs.map (position s q c) = z ↔ Rows v s q c xs z) from this _ (fun _ h => h)
  intro xs
  induction xs generalizing z with
  | nil =>
    intro _
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    intro sub
    have hd := position_iff w (sub x (.head _))
    have tl := fun z => @ih z (fun y m => sub y (.tail _ m))
    constructor
    · rintro rfl
      exact .cons ((hd _).mp rfl) ((tl _).mp rfl)
    · intro r
      cases r with
      | cons a b => simp only [List.map,(hd _).mpr a,(tl _).mpr b]



theorem criterion (mode v i f q z) :
    run mode v i f q = some z ↔
      NoticeLedger.Valid f ∧ Enough f q ∧ Compatible i f.raw q ∧
      let k := NoticeLog.complete i f.raw q
      ∃ b, Ready .separate k f.raw q b ∧ (∃ ys, Admissible f.raw ys) ∧
        ∀ ys, Admissible f.raw ys →
          (∃ xs, IndependentFacts.Possible v f.raw q b ys xs) ∧
          ∀ xs, IndependentFacts.Possible v f.raw q b ys xs →
            Witness mode v k f.raw q ⟨b,ys,xs⟩ ∧
            Rows v f.raw q ⟨b,ys,xs⟩ xs z := by
  constructor
  · intro h
    obtain ⟨a,g,r,b,u,_,m,cases⟩ := (run_iff ..).mp h
    refine ⟨a,g,r,b,u,m,fun ys j => ⟨(cases ys j).1,fun xs t => ?_⟩⟩
    obtain ⟨w,e⟩ := every h u j t
    exact ⟨w,(rows_iff w).mp e⟩
  · rintro ⟨a,g,r,b,u,⟨ys,m⟩,all⟩
    obtain ⟨xs,p⟩ := (all ys m).1
    have w := ((all ys m).2 xs p).1
    refine (run_iff ..).mpr ⟨a,g,r,b,u,w.coherent,⟨ys,m⟩,fun l j =>
      ⟨(all l j).1,fun cells h => ?_⟩⟩
    obtain ⟨t,e⟩ := (all l j).2 cells h
    exact ⟨t.allowed,(rows_iff t).mpr e⟩

theorem each (w : Witness mode v k s q c) (a : RefundDoubt.Position) :
    a ∈ Other.table s q c ↔ ∃ x ∈ c.costs, Matches v s q c x a := by
  rw [Other.table,List.mem_map]
  exact ⟨fun ⟨y,h,e⟩ => ⟨y,h,(position_iff w h a).mp e⟩,
    fun ⟨y,h,e⟩ => ⟨y,h,(position_iff w h a).mpr e⟩⟩

theorem payment (w : Witness mode v k s q c) (j : x ∈ c.costs) {m : Model.Recourse}
    (hm : m ∈ x.history.actual.payments) :
    x.history.pick q.plan.election = some m.path ∧
    (∀ p ∈ RefundDoubt.routes s q c x, p = m.path) ∧
    x.history.actual.paid + (position s q c x).left = x.history.e.claim.limit ∧
    (x.history.cash.fromCreditor = 0 ∨ x.history.cash.fromDebtor = 0) := by
  obtain ⟨_,_,_,_,_,all⟩ := Bases.source _ _ _ _ _ _ w.series
  obtain ⟨_,_,src⟩ := all x j
  have p := bindingPayment _ q.plan.election _ (Bases.actual w.ready.2.1 src m hm).2.1 hm
  have a := once (w.valid j)
  exact ⟨p,fun y r => (((route_iff w j y).mp r x (grouped q j).1).1 _ p).symm,
    Nat.add_sub_of_le a.1,a.2⟩

theorem twoPayments (w : Witness mode v k s q c) {y : Cell}
    (j : x ∈ c.costs) (l : y ∈ c.costs) {m n : Model.Recourse}
    (hm : m ∈ x.history.actual.payments) (hn : n ∈ y.history.actual.payments) :
    (m.payment = n.payment → x = y ∧ m = n) ∧
    (q.unit = .together ∨ x = y → m.path = n.path) := by
  constructor
  · intro same
    obtain ⟨_,_,_,_,_,all⟩ := Bases.source _ _ _ _ _ _ w.series
    obtain ⟨_,_,left⟩ := all x j
    obtain ⟨_,_,right⟩ := all y l
    obtain ⟨mx,_,a⟩ := Bases.actual w.ready.2.1 left m hm
    obtain ⟨ny,_,b⟩ := Bases.actual w.ready.2.1 right n hn
    rw [same,b] at a
    have eq := (List.cons.inj a).1.symm
    exact ⟨oneID w.series j l (mx.symm.trans ((congrArg Model.Recourse.source eq).trans ny)),eq⟩
  · rintro (both|rfl)
    · obtain ⟨_,_,_,joint⟩ := w.series
      exact oneChoice joint both j l (payment w j hm).1 (payment w l hn).1
    · exact Option.some.inj ((payment w j hm).1.symm.trans (payment w j hn).1)



theorem disputedReturns (w : Witness mode v k s q c) {m n : Model.Recourse}
    (hm : LocalReasons.OtherReturn k c.sheet q c.costs m)
    (hn : LocalReasons.OtherReturn k c.sheet q c.costs n) (diff : m.source ≠ n.source) :
    m.payment ≠ n.payment ∧
    ∀ r ∈ [m,n], (∃ e : Life.Event, ∃ status,
        r.payment = e.id ∧ (status = .unknown ∨ status = .excluded) ∧
        (e,[r],.error (.condition status)) ∈ Linked.reasons k c.sheet) ∧
      ∀ y ∈ c.costs, ∀ t ∈ y.history.actual.payments,
        r.source ≠ t.source ∧ r.payment ≠ t.payment := by
  have one (r) (h : LocalReasons.OtherReturn k c.sheet q c.costs r) :
      k.input.story.rules.reimbursements.filter (fun a => a.payment == r.payment) = [r] := by
    obtain ⟨e,_,mark,_⟩ := h
    have hit : r ∈ marks k.input.story.rules e := by simp [mark]
    rw [(beq_iff_eq ..).mp (List.mem_filter.mp hit).2]
    exact mark
  constructor
  · intro same
    have first := one m hm
    rw [same,one n hn] at first
    exact diff (congrArg Model.Recourse.source (List.cons.inj first).1.symm)
  intro r hr
  have h : LocalReasons.OtherReturn k c.sheet q c.costs r := by
    simp at hr
    rcases hr with rfl|rfl <;> assumption
  obtain ⟨e,u,id,status,memo,_,_,out⟩ := LocalReasons.otherReason h
  refine ⟨⟨e,u,id,status,memo⟩,fun y j t ht => ?_⟩
  obtain ⟨_,_,_,_,_,all⟩ := Bases.source _ _ _ _ _ _ w.series
  obtain ⟨_,_,src⟩ := all y j
  obtain ⟨key,_,only⟩ := Bases.actual w.ready.2.1 src t ht
  have different := (out y j).symm
  rw [←key] at different
  refine ⟨different,fun eq => ?_⟩
  rw [←eq,one r h] at only
  exact different (congrArg Model.Recourse.source (List.cons.inj only).1)



def report (mode : Linked.Mode) (v : Bases.Reading) (i : Request) (f : NoticeLedger.File)
    (q : Question) : Linked.Report :=
  let k := NoticeLog.complete i f.raw q
  let ok := accepts i f q
  ⟨i,Integrated.evaluate i strict,if ok then some (Integrated.evaluate k strict) else none,
    mode,v,f.raw,q,if ok then frame .separate k f.raw q else none,run mode v i f q⟩

def inspect (mode v i f q) :=
  let r := report mode v i f q
  let k := NoticeLog.complete i f.raw q
  (r,r.sheet.map (fun b => (Linked.reasons i b,Linked.reasons k b)))

theorem explanations (h : run mode v i f q = some z) :
    let k := NoticeLog.complete i f.raw q
    let out := inspect mode v i f q
    ∃ c, Witness mode v k f.raw q c ∧ Rows v f.raw q c c.costs z ∧
      out.1.original = i ∧ out.1.first = Integrated.evaluate i strict ∧
      out.1.reviewed = some (Integrated.evaluate k strict) ∧ out.1.mail = f.raw ∧
      out.2 = some (Linked.reasons i c.sheet,Linked.reasons k c.sheet) ∧
      k.base.story = i.base.story ∧ k.base.facts = i.base.facts ∧
      k.documents = i.documents ∧ k.payouts = i.payouts ∧ k.base.offers = i.base.offers ∧
      (∀ n, Separate.cash i n .refund + Separate.remainder i c.sheet.book n =
        capacity c.sheet.book.answer.principal n) ∧
      (Integrated.evaluate k strict = .ok c.sheet.book ↔ c.sheet.stamp = .certified) := by
  obtain ⟨c,w,b⟩ := existsCase h
  obtain ⟨a,e,t,_⟩ := (run_iff ..).mp h
  have ok := (accepts_iff ..).mpr ⟨a,e,t⟩
  have frm := (frame_iff ..).mpr w.ready
  refine ⟨c,w,(rows_iff w).mp b,rfl,rfl,by simp [inspect,report,ok],rfl,
    by simp [inspect,report,ok,frm],rfl,rfl,rfl,rfl,rfl,fun n => Separate.identity w.ready.2.1 n,?_⟩
  have r := w.ready.2.1
  cases g : c.sheet.stamp <;> rw [g] at r
  · exact iff_of_true (Integrated.graph.mpr r) rfl
  · simp [r.2.1]

end Dogma.ReceiptEvidence
