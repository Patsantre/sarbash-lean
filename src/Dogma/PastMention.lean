import Dogma.ReceiptWindowAnswer



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.PastMention
open Receipt Later Redress Redress.Cooperate


def after (p : Protest) (d : DebtPaper) (r : Report) :=
  r.delivered != some d.number ||
    r.atReply.any (fun t => p.denial.address.whenAt.earlier t)

def After (p : Protest) (d : DebtPaper) (r : Report) :=
  r.delivered=some d.number → ∃ t, r.atReply=some t ∧ p.denial.address.whenAt.earlier t=true

theorem after_iff (p d r) : after p d r=true ↔ After p d r := by
  cases e : r.atReply <;> by_cases w : r.delivered=some d.number <;>
    simp [after,After,e,w,Option.any]

def mention (a : Ledger) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) :=
  linked a d && p.denial.act == Receipt.Action.issue && o.reply.isNone &&
    identifies a.file x.base o.act.time o.papers p &&
    o.act.time.through p.denial.address.whenAt &&
    x.reports.all (after p d)

def Mention (a : Ledger) (x : Book) (o : Offer) (d : DebtPaper) (p : Protest) :=
  Stable a d ∧ p.denial.act=.issue ∧ o.reply=none ∧
    Identifies a.file x.base o.act.time o.papers p ∧
    o.act.time.through p.denial.address.whenAt=true ∧
    ∀ r ∈ x.reports, After p d r

theorem mention_iff (a x o d p) : mention a x o d p=true ↔ Mention a x o d p := by
  cases k : o.reply <;> simp [mention,Mention,k,linked_iff,identifies_iff,
    List.all_eq_true,after_iff,and_assoc]

def history (a : Ledger) (x : Book) (o : Offer) :=
  o.papers.original.any fun d => o.protest.any (mention a x o d)

def HistoryAt (a : Ledger) (x : Book) (o : Offer) :=
  ∃ d p, o.papers.original=some d ∧ o.protest=some p ∧ Mention a x o d p

theorem history_iff (a x o) : history a x o=true ↔ HistoryAt a x o := by
  cases b : o.papers.original <;> cases h : o.protest <;>
    simp [history,HistoryAt,Option.any,b,h,mention_iff]

def inspect (i : Input) : Option Book := do
  let x ← Ordered.check i.ledger
  if i.offer.all (fun o => retained i.ledger x o ||
    (i.prior.isNone && history i.ledger x o)) then some x else none

def CourseAt (i : Input) (x : Book) :=
  Ordered.Tracked i.ledger x ∧ ∀ o, i.offer=some o →
    Unspent i.ledger x o ∨ i.prior=none ∧ HistoryAt i.ledger x o

theorem inspect_iff (i x) : inspect i = some x ↔ CourseAt i x := by
  have noneTest (xs : Option Protest) : xs.isNone=true ↔ xs=none := by cases xs <;> simp
  simp only [inspect,CourseAt,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Ordered.check_iff]
  cases i.offer <;> simp [Option.all,retained_iff,history_iff,noneTest]

theorem extends_old {i x} (h : During.inspect i=some x) : inspect i=some x :=
  (inspect_iff ..).mpr (let u := (During.inspect_iff ..).mp h
    ⟨u.1,fun o p => .inl (u.2 o p)⟩)

theorem added {i x} (h : inspect i=some x) (n : During.inspect i=none) :
    ∃ o d p r t, i.offer=some o ∧ o.papers.original=some d ∧ o.protest=some p ∧
      p.denial.act=.issue ∧ o.reply=none ∧ r ∈ x.reports ∧
      r.delivered=some d.number ∧ r.atReply=some t ∧
      p.denial.address.whenAt.earlier t=true := by
  have u := (inspect_iff ..).mp h
  have no (j : ∀ o, i.offer=some o → Unspent i.ledger x o) : False := by
    have t := (During.inspect_iff ..).mpr ⟨u.1,j⟩
    rw [n] at t
    contradiction
  cases e : i.offer with
  | none => exact (no (by simp [e])).elim
  | some o =>
    rcases u.2 o e with w | ⟨_,d,p,j,k,m,a,b,_,_,y⟩
    · exact (no (by simpa [e] using w)).elim
    by_cases q : ∃ r ∈ x.reports, r.delivered=some d.number
    · obtain ⟨r,v,g⟩ := q
      obtain ⟨t,z,l⟩ := y r v g
      exact ⟨o,d,p,r,t,rfl,j,k,a,b,v,g,z,l⟩
    apply False.elim
    apply no
    rintro w xw f xf
    obtain rfl := Option.some.inj (e.symm.trans xw)
    obtain rfl := Option.some.inj (j.symm.trans xf)
    exact ⟨m,fun r v g => q ⟨r,v,g⟩⟩

def examine (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) :=
  (inspect i).map (decideOn clock v w c i)

def Describes (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) (r : Result) :=
  ∃ x, CourseAt i x ∧
    r.account.original = x.base ∧ total i.ledger.entries + r.account.left = x.base.units ∧
    (r.account.confirm = true ↔ ∃ e t, (e,t) ∈ i.ledger.entries.zip x.reports ∧
      Series.anyOpen (pending v i.ledger x.base e t) = true) ∧
    (r.previous = true ↔ ∃ p, i.prior = some p ∧ Continuing v i.ledger x p) ∧
    (r.fresh = true ↔ ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ DenialAt clock i.ledger x o) ∧
    (r.creditorLate = true ↔ (∃ z, Covered clock v w i x z) ∨ c = .special ∧ r.fresh = true) ∧
    ∀ z, r.protectedPart = some z ↔ Covered clock v w i x z


private theorem account_eq (a b : Active.Status) (k : b.original = a.original)
    (l : a.left = b.left) (m : a.confirm = b.confirm) : a = b := by
  cases a; cases b
  simp_all only [Active.Status.mk.injEq,and_self]

theorem examine_iff (clock : Window) (v w c i r) : examine clock v w c i = some r ↔ Describes clock v w c i r := by
  constructor
  · unfold examine
    cases h : inspect i with
    | none => simp
    | some x =>
      rintro ⟨⟩
      have u := (inspect_iff ..).mp h
      exact ⟨x,u,rfl,(Ordered.money u.1 v).2,outstanding_iff ..,previous_iff ..,
        active_iff ..,late_iff ..,allowed_iff clock v w i x⟩
  · rintro ⟨x,h,b,s,q,p,n,d,t⟩
    have eqP := Bool.eq_iff_iff.mpr ((previous_iff ..).trans p.symm)
    have eqN := Bool.eq_iff_iff.mpr ((active_iff ..).trans n.symm)
    rw [←eqN] at d
    have eqD := Bool.eq_iff_iff.mpr ((late_iff ..).trans d.symm)
    have eqQ := Bool.eq_iff_iff.mpr ((outstanding_iff ..).trans q.symm)
    have eqL : (status v i.ledger x).left = r.account.left :=
      Nat.add_left_cancel ((Ordered.money h.1 v).2.trans s.symm)
    have eqA : status v i.ledger x = r.account := account_eq _ _ b eqL eqQ
    have eqT : allowed clock v w i x = r.protectedPart := by
      simp only [←allowed_iff] at t
      cases u : allowed clock v w i x with
      | some z => exact ((t z).mpr u).symm
      | none =>
        cases j : r.protectedPart with
        | none => rfl
        | some z => have := (t z).mp j; rw [u] at this; contradiction
    rw [examine,(inspect_iff ..).mpr h]
    cases r
    simp only [Option.map,decideOn,eqA,eqP,eqN,eqD,eqT]

theorem units_iff (clock : Window) (v w c i n) :
    ((examine clock v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true ↔
    ∃ x o, CourseAt i x ∧ i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
      (DenialAt clock i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
      total i.ledger.entries ≤ n ∧ n < total i.ledger.entries + o.act.what.units := by
  have mem (z : Option Delay.Part) :
      z.any (fun p => p.covers n) = true ↔ ∃ p, z = some p ∧ p.covers n = true := by
    cases z <;> simp [Option.any]
  have a (z) : (examine clock v w c i).bind Result.protectedPart = some z ↔
      ∃ x, CourseAt i x ∧ Covered clock v w i x z := by
    simp only [examine,←inspect_iff,←allowed_iff]
    cases inspect i <;> simp [decideOn,Option.map,Option.bind]
  rw [mem]
  simp only [a,Covered,Delay.Part.covers,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩; exact ⟨x,o,h,t,g,r,d,lo,hi⟩
  · rintro ⟨x,o,h,t,g,r,d,lo,hi⟩; exact ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩


theorem unchanged {clock v w c i r} (h : During.examine clock v w c i=some r) :
    examine clock v w c i=some r := by
  obtain ⟨x,p,rfl⟩ := Option.map_eq_some'.mp h
  rw [examine,extends_old p]
  rfl

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.PastMention
