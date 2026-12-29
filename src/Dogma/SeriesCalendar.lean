import Dogma.SeriesDateCheck
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series.Dates.Calendar
open Life Life.Ledger Revision Integrated

structure Timed where
  item : ProposalCheck.Offer
  since : Day
  deriving Repr, DecidableEq



structure Input where
  source : Integrated.Request
  file : File
  offers : List Timed
  first : Day

def last (i : Input) := i.source.base.story.raw.asOf
def ledger (i : Input) := i.source.base.story.raw.events
def relevant (i : Input) (e : Event) :=
  decide (e.id ∈ i.file.costs.map Pair.Cost.source)
def start (i : Input) :=
  (ledger i).any (fun e => relevant i e && e.day==i.first) &&
  (ledger i).all (fun e => !relevant i e || decide (i.first≤e.day))

def known (i : Input) (u : Timed) :=
  decide (u.since≤last i) &&
  (ledger i).any (fun e => e.id==u.item.source && decide (e.day≤u.since))
def allowed (i : Input) :=
  decide (i.first≤last i) && start i &&
  i.offers.map Timed.item==i.source.base.offers && i.offers.all (known i)

def Valid (i : Input) :=
  i.first≤last i ∧
  (∃ e ∈ ledger i, e.id ∈ i.file.costs.map Pair.Cost.source ∧ e.day=i.first) ∧
  (∀ e ∈ ledger i, e.id ∈ i.file.costs.map Pair.Cost.source → i.first≤e.day) ∧
  i.offers.map Timed.item=i.source.base.offers ∧
  ∀ u ∈ i.offers, u.since≤last i ∧ ∃ e ∈ ledger i, e.id=u.item.source ∧ e.day≤u.since

theorem allowed_iff (i) : allowed i=true ↔ Valid i := by
  have imp (x y : Prop) [Decidable x] : (¬x ∨ y) ↔ (x → y) := by
    by_cases q : x <;> simp [q]
  simp only [allowed,Valid,start,List.any_eq_true,List.all_eq_true,known,relevant,and_assoc,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,imp]

def active (i : Input) (d : Day) :=
  (i.offers.filter fun u => decide (u.since≤d)).map Timed.item

def request (i : Input) (d : Day) : Integrated.Request :=
  let b := onDay i.source d
  {b with base:={b.base with offers:=active i d}}

theorem paths (i d x) :
    x ∈ (request i d).base.offers ↔ ∃ u ∈ i.offers, u.item=x ∧ u.since≤d := by
  simp only [request,active,List.mem_map,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨_,⟨a,b⟩,c⟩ => ⟨_,a,c,b⟩,fun ⟨_,a,c,b⟩ => ⟨_,⟨a,b⟩,c⟩⟩

theorem persists (i : Input) (e f : Day) (x : ProposalCheck.Offer) (h : e≤f)
    (here : x ∈ (request i e).base.offers) : x ∈ (request i f).base.offers := by
  obtain ⟨u,p,k,m⟩ := (paths ..).mp here
  exact (paths ..).mpr ⟨u,p,k,Nat.le_trans m h⟩

theorem finalList (i) (h : Valid i) : active i (last i)=i.source.base.offers := by
  have keep (xs : List Timed) (p : ∀ u ∈ xs, u.since≤last i) :
      (xs.filter fun u => decide (u.since≤last i))=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.filter,decide_eq_true (p a (.head _)),if_true]
      rw [ih (fun u k => p u (.tail _ k))]
  rw [active,keep _ (fun u k => (h.2.2.2.2 u k).1),h.2.2.2.1]

theorem sameFinal (i) (h : Valid i) : request i (last i)=i.source := by
  unfold request
  rw [finalList i h]
  rfl

theorem actual (i d p q z w)
    (a : Integrated.evaluate (request i d) p=.ok z)
    (b : Integrated.evaluate (onDay i.source d) q=.ok w) :
    z.answer.principal=w.answer.principal ∧
    (request i d).input.story=(onDay i.source d).input.story ∧
    (request i d).payouts=(onDay i.source d).payouts ∧
    (request i d).documents=(onDay i.source d).documents :=
  ⟨Integrated.same_principal a b rfl,rfl,rfl,rfl⟩

end Dogma.Repeat.Common.Series.Dates.Calendar
