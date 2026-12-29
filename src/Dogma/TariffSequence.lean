import Dogma.TransferTariff




set_option autoImplicit false
namespace Dogma.Cession.TariffSequence
open Bank Bank.Price TransferTariff



structure Further where
  x : Placement
  banks : Banks
  buyer : Pair.Line
  special : Bool
  refunds : History

structure File where
  first : Story
  more : List Further



def attach (a : Story) (d : Further) : Story :=
  ⟨d.x, d.banks, a.whole, a.old, d.buyer, d.special, d.refunds⟩

def tail (f : File) := f.more.map (attach f.first)
def steps (f : File) := f.first :: tail f
def capital (f : File) := f.first.x.r.b.units
def recipients (f : File) := f.first.x.m.old :: (steps f).map (fun h => h.x.m.next)
def numbers (f : File) := f.first.x.former :: (steps f).map (fun h => h.x.current)

def total {α : Type} (g : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => g a + total g xs

def portion (h : Story) := h.x.bargain.quantity
def issued (h : Story) := splitAt h.x.r h.x.m (portion h)
def kept (f : File) := capital f - total portion (steps f)


def checkChain (t : Moment) (r : Right) : List Story → Bool
  | [] => true
  | h :: hs => decide (h.x.r = r) && decide (transfer h.x t = some (issued h)) &&
      checkChain t (issued h).prior hs

def Chain (t : Moment) (r : Right) : List Story → Prop
  | [] => True
  | h :: hs => h.x.r = r ∧ Title h.x t (issued h) ∧ Chain t (issued h).prior hs

theorem chain_iff (t r hs) : checkChain t r hs = true ↔ Chain t r hs := by
  induction hs generalizing r with
  | nil => simp [checkChain, Chain]
  | cons h hs ih =>
    simp only [checkChain, Chain, Bool.and_eq_true, decide_eq_true_eq, transfer_iff,
      ih, and_assoc]

def moves (f : File) : List (Item Unit) :=
  (steps f).map fun h => ⟨h.x.m.id, h.x.m.deal, h.x.m.date, ()⟩


def titles (f : File) (t : Moment) :=
  checkChain t f.first.x.r (steps f) && Trace.ordered (moves f) &&
    Many.distinct (recipients f)

def Titles (f : File) (t : Moment) :=
  Chain t f.first.x.r (steps f) ∧ Trace.Admissible (moves f) ∧
    Many.Distinct (recipients f)

theorem titles_iff (f t) : titles f t = true ↔ Titles f t := by
  simp only [titles, Titles, Bool.and_eq_true, chain_iff, Trace.ordered_iff,
    Many.distinct_iff, and_assoc]

theorem every_title {t r hs} (ok : Chain t r hs) :
    ∀ h ∈ hs, Title h.x t (issued h) := by
  induction hs generalizing r with
  | nil => simp
  | cons h hs ih =>
    rw [Chain] at ok
    exact List.forall_mem_cons.mpr ⟨ok.2.1, ih ok.2.2⟩

theorem strict_total {t r hs} (ok : Chain t r hs) (positive : 0 < r.b.units) :
    total portion hs < r.b.units := by
  induction hs generalizing r with
  | nil => exact positive
  | cons h hs ih =>
    rw [Chain] at ok
    obtain ⟨rfl, ht, rest⟩ := ok
    obtain ⟨sum, size, _, _, pos, _⟩ := shares ht
    have less := ih rest pos
    rw [total]
    unfold portion at *
    omega

theorem division {f t} (ok : Titles f t) :
    0 < kept f ∧ kept f + total portion (steps f) = capital f ∧
    (∀ h ∈ steps f, 0 < portion h ∧ (issued h).acquired.b.creditor = h.x.m.next) := by
  have first := every_title ok.1 f.first (List.mem_cons_self ..)
  have pos : 0 < f.first.x.r.b.units := Nat.lt_trans first.2.2.2.1 first.2.2.2.2.1
  have bound := strict_total ok.1 pos
  unfold kept capital
  refine ⟨by omega, by omega, fun h mem => ?_⟩
  exact ⟨(every_title ok.1 h mem).2.2.2.1, rfl⟩

def payments (f : File) := f.first.old :: (steps f).map Story.buyer

def stamps (l : Pair.Line) : List (Item Unit) :=
  [⟨l.wire.id, l.wire.reference.deal, l.wire.ordered, ()⟩,
   ⟨l.credit.id, l.credit.reference.deal, l.credit.booked, ()⟩]

def events (f : File) := moves f ++ (payments f).bind stamps
def deposits (f : File) (t : Moment) := (steps f).bind (fun h => byDate h.refunds t)
def keys (f : File) (t : Moment) :=
  (events f).map Item.uid ++ (deposits f t).map Item.uid
def times (f : File) (t : Moment) :=
  (events f).map Item.time ++ (deposits f t).map Item.time


def aligned (a h : Story) :=
  h.x.former == a.x.former && h.x.unit == a.x.unit && h.x.citizen == a.x.citizen &&
  h.banks.debtorBank == a.banks.debtorBank && h.banks.was == a.banks.was

def LineFacts (a h : Story) (t : Moment) :=
  h.x.former = a.x.former ∧ h.x.unit = a.x.unit ∧ h.x.citizen = a.x.citizen ∧
  h.banks.debtorBank = a.banks.debtorBank ∧ h.banks.was = a.banks.was ∧
  Settled h t h.buyer h.x.current (portion h) ∧ Refunds h t



def check (f : File) (t : Moment) :=
  let a := f.first
  titles f t && Many.distinct (numbers f) && Trace.ordered (events f) &&
    Many.distinct (keys f t) && Many.distinct (times f t) &&
    appliesTo a.x a.banks a.whole a.old.credit.booked &&
    settled a t a.old a.x.former (kept f) &&
    (steps f).all (fun h => aligned a h && settled h t h.buyer h.x.current (portion h) &&
      verified h t)

def Valid (f : File) (t : Moment) :=
  let a := f.first
  Titles f t ∧ Many.Distinct (numbers f) ∧ Trace.Admissible (events f) ∧
  Many.Distinct (keys f t) ∧ Many.Distinct (times f t) ∧
  Applies a.x a.banks a.whole a.old.credit.booked ∧
  Settled a t a.old a.x.former (kept f) ∧
  ∀ h ∈ steps f, LineFacts a h t

theorem check_iff (f t) : check f t = true ↔ Valid f t := by
  simp only [check, Valid, Bool.and_eq_true, titles_iff, Many.distinct_iff,
    Trace.ordered_iff, scope, settled_iff, List.all_eq_true, aligned, beq_iff_eq,
    verified_iff, LineFacts, and_assoc]

theorem lines {f t} (ok : Valid f t) :
    ∀ h ∈ steps f, LineFacts f.first h t := ok.2.2.2.2.2.2.2

theorem posted_amount {h t l k n} (ok : Settled h t l k n) :
    l.credit.received = true ∧ l.credit.number = k ∧ l.credit.amount = n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,b,c,_⟩ := ok
  exact ⟨a,b,c⟩

def paidPart (h : Story) := h.buyer.credit.amount
def principal (f : File) := f.first.old.credit.amount + total paidPart (steps f)



theorem recipients_paid {f t} (ok : Valid f t) :
    Many.Distinct (recipients f) ∧ Many.Distinct (numbers f) ∧
    f.first.old.credit.received = true ∧
    owner f.first.x f.first.old.credit.number = some f.first.x.m.old ∧
    f.first.old.credit.amount = kept f ∧
    ∀ h ∈ steps f, h.buyer.credit.received = true ∧
      owner h.x h.buyer.credit.number = some h.x.m.next ∧ paidPart h = portion h := by
  have ht := every_title ok.1.1
  have dif := (ht f.first (List.mem_cons_self ..)).2.2.1
  obtain ⟨p,q,r⟩ := posted_amount ok.2.2.2.2.2.2.1
  refine ⟨ok.1.2.2, ok.2.1, p, (account _ _ _ dif).mpr (.inl ⟨q,rfl⟩), r, ?_⟩
  intro h mem
  obtain ⟨_,_,_,_,_,line,_⟩ := lines ok h mem
  obtain ⟨u,w,n⟩ := posted_amount line
  exact ⟨u, (account _ _ _ (ht h mem).2.2.1).mpr (.inr ⟨w,rfl⟩), n⟩

theorem total_eq {α : Type} (g j : α → Nat) (xs : List α)
    (same : ∀ a ∈ xs, g a = j a) : total g xs = total j xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp same
    rw [total, total, a, ih b]

theorem principal_eq {f t} (ok : Valid f t) :
    total paidPart (steps f) = total portion (steps f) ∧ principal f = capital f := by
  obtain ⟨_,_,_,_,old,ps⟩ := recipients_paid ok
  have eq := total_eq paidPart portion (steps f) (fun h m => (ps h m).2.2)
  exact ⟨eq, by rw [principal, eq, old, (division ok.1).2.1]⟩

end Dogma.Cession.TariffSequence
