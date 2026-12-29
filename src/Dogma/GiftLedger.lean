import Dogma.ReturnBeforeExpenseBalance




set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Dogma.Repeat.GiftLedger
open Life Immediate
open ReimbursementCost




inductive Allocation where
  | onAccount
  | separate
  | unknown
  deriving Repr, DecidableEq





structure Facts where
  gift : EventId → Allocation := fun _ => .unknown
  confirmed : EventId → Option Moment := fun _ => none

def stamp (f : Facts) (r : Payment) := (f.confirmed r.wire.id).getD r.time

def booked (f : Facts) (b : Book) (r : Payment) :=
  own b r || f.gift r.wire.id == .onAccount




def routing (d : Dossier) (f : Facts) : Dossier :=
  let b := d.book
  let use := booked f b
  {d with book := {b with
    rows := b.rows.filter use
    other := b.other ++ (b.rows.filter fun r => !(use r)).map Payment.debit}}

theorem route_identity (d : Dossier) (f : Facts)
    (all : ∀ r ∈ d.book.rows, booked f d.book r=true) : routing d f=d := by
  have ea : d.book.rows.filter (booked f d.book)=d.book.rows := by
    revert all
    induction d.book.rows with
    | nil => intro; rfl
    | cons x xs ih =>
      intro h
      simp only [List.filter_cons,h x (.head _),if_true,ih (fun r m => h r (.tail _ m))]
  have eb : (d.book.rows.filter fun r => !(booked f d.book r))=[] := by
    apply List.filter_eq_nil.mpr
    intro r m
    simp [all r m]
  simp only [routing,ea,eb,List.map_nil,List.append_nil]

theorem ready_identity {d : Dossier} (h : Ready d) (f : Facts) : routing d f=d :=
  route_identity d f (fun r m => by simp [booked,h.2 r m])

theorem old_boundary (d : Dossier) :
    ready d=true ↔ Documented d ∧ ∀ j, expense d.book j=received j d.book.rows := by
  rw [ready_iff, Ready]
  apply and_congr_right
  intro v
  exact ⟨fun h j => (equal_iff v.2 j).mpr (fun r m _ => h r m),
    fun h r m => (equal_iff v.2 _).mp (h r.wire.source) r m rfl⟩

theorem missed_iff {d : Dossier} (v : Documented d) :
    ready d=false ↔ ∃ r ∈ d.book.rows, funding d.book r=.gift := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    have ok : Ready d := by
      refine ⟨v,fun r m => ?_⟩
      cases e : own d.book r with
      | true => rfl
      | false => exact False.elim (no ⟨r,m,by simp [funding,e]⟩)
    rw [(ready_iff _).mpr ok] at fail
    contradiction
  · rintro ⟨r,m,g⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    exact Nat.ne_of_lt (giftGap v.2 m g) (((old_boundary d).mp ok).2 _)


theorem same_asset {d : Dossier} (v : Documented d) {r s : Payment}
    (m : r ∈ d.book.rows) (n : s ∈ d.book.rows) (k : r.lot=s.lot) :
    (funding d.book r=.gift ↔ funding d.book s=.gift) ∧
    own d.book r=own d.book s := by
  have e : r.wire.debtor=s.wire.debtor :=
    (perRow v.2 m).1.2.1.trans (perRow v.2 n).1.2.1.symm
  have p : own d.book r=own d.book s := by simp only [own,k,e]
  refine ⟨?_,p⟩
  cases w : own d.book s <;>
    by_cases a : r.wire.payer=r.wire.debtor <;> by_cases b : s.wire.payer=s.wire.debtor <;>
    simp [funding,p,w,a,b]

theorem one_asset_budget {d : Dossier} (v : Documented d)
    {a b : Debit} {xs ys zs : List Debit}
    (cut : d.book.debits=xs++a::(ys++b::zs)) (key : a.lot=b.lot) :
    a.id≠b.id ∧ ∃ l ∈ d.book.lots, Backed a l ∧ Backed b l ∧
      spent l.id xs+a.amount+spent l.id ys+b.amount+spent l.id zs ≤ l.amount :=
  noReuse v.2.2.2.2.1 cut key

theorem entire_budget (d : Dossier) (f : Facts) (id : Key) :
    spent id (routing d f).book.debits=spent id d.book.debits := by
  unfold spent
  simp only [Book.debits,routing,count_append,Nat.add_assoc]
  congr 1
  induction d.book.rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : booked f d.book r <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.map_cons,countBy] <;> omega

def charge (d : Dossier) (f : Facts) (j : EventId) (visible : Moment → Bool) :=
  countBy (fun r : Payment => r.wire.source)
    (fun r => if visible (stamp f r) then debitOf d.book r else 0) j d.book.rows

def beforeCharge (d : Dossier) (f : Facts) (r : ReturnBeforeExpense.Cash) :=
  charge d f r.source (fun u => u.earlier (atEvent r.event))

def now (d : Dossier) (f : Facts) (j : EventId) :=
  charge d f j (fun u => u.through d.packet.asOf)

theorem charge_mono (d : Dossier) (f : Facts) (j : EventId) {p q : Moment → Bool}
    (imp : ∀ t, p t=true → q t=true) :
    charge d f j p ≤ charge d f j q := by
  unfold charge
  induction d.book.rows with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [countBy,countBy]
    apply Nat.add_le_add _ ih
    by_cases k : p (stamp f x)=true
    · simp [k,imp _ k]
    · simp [k]

theorem charge_le (d : Dossier) (f : Facts) (j : EventId) (p : Moment → Bool) :
    charge d f j p ≤ expense d.book j := by
  have h := charge_mono d f j (p:=p) (q:=fun _ => true) (fun _ _ => rfl)
  simpa only [charge,if_true,expense] using h

theorem charge_full (d : Dossier) (f : Facts) (j : EventId) (p : Moment → Bool) :
    charge d f j p=expense d.book j ↔
      ∀ r ∈ d.book.rows, r.wire.source=j → 0<debitOf d.book r → p (stamp f r)=true := by
  unfold charge expense
  have aux (xs : List Payment) :
      let a := countBy (fun r : Payment => r.wire.source)
        (fun r => if p (stamp f r) then debitOf d.book r else 0) j xs
      let b := countBy (fun r : Payment => r.wire.source) (debitOf d.book) j xs
      a ≤ b ∧ (a=b ↔ ∀ r ∈ xs, r.wire.source=j → 0<debitOf d.book r → p (stamp f r)=true) := by
    induction xs with
    | nil => simp [countBy]
    | cons x xs ih =>
      obtain ⟨le,eq⟩ := ih
      simp only [countBy,List.mem_cons,or_imp,forall_and,forall_eq,←eq]
      by_cases e : x.wire.source=j <;> cases h : p (stamp f x) <;>
        simp [e,h,le] <;> omega
  exact (aux d.book.rows).2



theorem gross_iff {d : Dossier} (h : Documented d) (f : Facts) (j : EventId)
    (p : Moment → Bool) :
    charge d f j p=received j d.book.rows ↔
    ∀ r ∈ d.book.rows, r.wire.source=j → own d.book r=true ∧ p (stamp f r)=true := by
  constructor
  · intro eq
    have l := charge_le d f j p
    have b := expenseBound d.book j
    have e : expense d.book j=received j d.book.rows := by omega
    intro r m k
    have a := (equal_iff h.2 _).mp e r m k
    have am := (lineCost h.2 m).2.1.mpr a
    exact ⟨a,(charge_full d f j p).mp (eq.trans e.symm) r m k
      (am.symm ▸ (perRow h.2 m).1.2.2.2.2.2.2)⟩
  · intro y
    exact ((charge_full d f j p).mpr (fun r m k _ => (y r m k).2)).trans
      ((equal_iff h.2 _).mpr (fun r m k => (y r m k).1))

theorem gift_never {d : Dossier} (v : Documented d) {r : Payment} (m : r ∈ d.book.rows)
    (g : funding d.book r=.gift) (f : Facts) (p : Moment → Bool) :
    debitOf d.book r=0 ∧ charge d f r.wire.source p<received r.wire.source d.book.rows :=
  ⟨(lineCost v.2 m).2.2.mpr g,Nat.lt_of_le_of_lt (charge_le ..) (giftGap v.2 m g)⟩

end Dogma.Repeat.GiftLedger
