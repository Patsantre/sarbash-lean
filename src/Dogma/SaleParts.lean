import Dogma.SaleTitles
import Dogma.EventKeys





set_option autoImplicit false
namespace Dogma.Sale.Parts
open Signed Titles

abbrev Lot := Key × Nat

structure Stock where
  first : Nat
  more : List Lot
  deriving DecidableEq, Repr

def lots (f : File) (s : Stock) : List Lot := (f.bag,s.first) :: s.more


def paid : List Ticket → List Lot
  | [] => []
  | x :: xs => match x.package with
    | none => paid xs
    | some k => (k,x.act.what.units) :: paid xs

def total : List Lot → Nat
  | [] => 0
  | l :: ls => l.2 + total ls

theorem inPaid (xs : List Ticket) (k n) :
    (k,n) ∈ paid xs ↔ ∃ x ∈ xs, x.package = some k ∧ x.act.what.units = n := by
  induction xs with
  | nil => simp [paid]
  | cons a xs ih =>
    cases h : a.package <;> simp [paid,h,ih,or_and_right,exists_or,eq_comm]

def checked (f : File) (s : Stock) (x : Ticket) : Bool :=
  match x.package with
  | none => (transfer f.s).direct x.act && x.act.what.units == 1
  | some k => (fee f.s).direct x.act && decide ((k,x.act.what.units) ∈ lots f s)

def Proper (f : File) (s : Stock) (x : Ticket) : Prop :=
  (x.package = none ∧ Qualifies (transfer f.s) x.act ∧ x.act.what.units = 1) ∨
  (∃ k, x.package = some k ∧ Qualifies (fee f.s) x.act ∧ (k,x.act.what.units) ∈ lots f s)

theorem checked_iff (f s x) : checked f s x = true ↔ Proper f s x := by
  cases h : x.package <;> simp [checked,Proper,h,direct_iff]

def valid (f : File) (s : Stock) (r : Report) :=
  f.startOwner == f.s.seller && f.cashOwner == f.s.buyer &&
  EventKeys.distinct ((lots f s).map Prod.fst) &&
  (lots f s).all (fun l => decide (0 < l.2)) &&
  (seen f).all (checked f s) &&
  r.article.extra == 0 && r.payment.extra == 0 &&
  EventKeys.distinct ((paid (seen f)).map Prod.fst)

def Facts (f : File) (s : Stock) (r : Report) :=
  f.startOwner = f.s.seller ∧ f.cashOwner = f.s.buyer ∧
  EventKeys.Unique ((lots f s).map Prod.fst) ∧
  (∀ l ∈ lots f s, 0 < l.2) ∧ (∀ x ∈ seen f, Proper f s x) ∧
  r.article.extra = 0 ∧ r.payment.extra = 0 ∧
  EventKeys.Unique ((paid (seen f)).map Prod.fst)

theorem valid_iff (f s r) : valid f s r = true ↔ Facts f s r := by
  simp [valid,Facts,EventKeys.distinct_iff,List.all_eq_true,checked_iff,and_assoc]



def inspect (f : File) (s : Stock) : Option Report :=
  (Signed.read f.xs (deal f)).filter (valid f s)

def History (f : File) (s : Stock) (r : Report) :=
  selecting f.signs f.xs = [⟨f.signs.draft,f.s⟩] ∧ Result (deal f) r ∧ Facts f s r

theorem inspect_iff (f s r) : inspect f s = some r ↔ History f s r := by
  have h : History f s r ↔ Signed.read f.xs (deal f) = some r ∧ Facts f s r := by
    rw [read_iff,History,and_assoc]
    rfl
  rw [h,←valid_iff]
  cases e : Signed.read f.xs (deal f) with
  | none => simp [inspect,e,Option.filter]
  | some v =>
    by_cases k : valid f s v = true <;> simp [inspect,e,Option.filter,k]
    · intro a; rw [←a]; exact k
    intro a; rw [←a]; exact Bool.eq_false_iff.mpr k

variable {f : File} {s : Stock} {r : Report}

theorem signed (h : History f s r) : Signed.read f.xs (deal f) = some r :=
  (read_iff ..).mpr ⟨h.1,h.2.1⟩

theorem obligations (h : History f s r) :
    creates f.signs f.xs f.s transfer ∧ creates f.signs f.xs f.s fee ∧
    f.s.seller ≠ f.s.buyer ∧ f.s.articleKey ≠ f.s.priceKey ∧ 0 < f.s.price := by
  obtain ⟨_,a,b,c,_⟩ := formed (signed h)
  obtain ⟨g,p⟩ := bothDebts (signed h)
  exact ⟨g,p,a,b,c⟩

theorem balances (h : History f s r) :
    balance (transfer f.s) f.cut (deal f).events = r.article ∧
    balance (fee f.s) f.cut (deal f).events = r.payment := by
  obtain ⟨_,a,b,g,p,x,y,_⟩ := h.2.1
  exact ⟨(balance_iff ..).mpr ⟨a,g,x⟩,(balance_iff ..).mpr ⟨b,p,y⟩⟩



theorem volume_eq (f s) (xs : List Ticket)
    (m : ∀ x ∈ xs, x.act.time.through f.cut = true)
    (p : ∀ x ∈ xs, Proper f s x) :
    volume (fee f.s) f.cut (xs.map Ticket.act) = total (paid xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have z := ih (fun a ha => m a (.tail _ ha)) (fun a ha => p a (.tail _ ha))
    have t := m x (.head _)
    rcases p x (.head _) with ⟨e,q,_⟩ | ⟨k,e,q,_⟩
    · have n : ¬ (fee f.s).direct x.act = true :=
        fun a => no_double_use _ _ ⟨(direct_iff ..).mpr q,a⟩
      simp [volume,t,n,paid,e,z]
    · simp [volume,t,(direct_iff ..).mpr q,paid,e,total,z]

theorem accounting (h : History f s r) :
    r.payment.credited = total (paid (seen f)) ∧
    r.sellerAcquires = total (paid (seen f)) ∧
    total (paid (seen f)) + r.payment.openAmount = f.s.price ∧
    total (paid (seen f)) ≤ f.s.price ∧
    (r.payment.openAmount = 0 ↔ total (paid (seen f)) = f.s.price) ∧
    r.article.credited + r.article.openAmount = 1 := by
  obtain ⟨_,_,_,_,ok,_,extra,_⟩ := h.2.2
  obtain ⟨_,_,n,_,y,ga,pa,_,_,money⟩ := h.2.1
  have v : n = total (paid (seen f)) := ((received_iff ..).mpr y).symm.trans
    (volume_eq f s (seen f) (fun _ a => (List.mem_filter.mp a).2) ok)
  have c : r.payment.credited = total (paid (seen f)) :=
    (by simpa [extra] using pa.2.1 : r.payment.credited = n).trans v
  have b : total (paid (seen f)) + r.payment.openAmount = f.s.price := c ▸ pa.1
  exact ⟨c,money.trans c,b,by omega,by omega,ga.1⟩

theorem registered (h : History f s r) (k n) (m : (k,n) ∈ paid (seen f)) :
    (k,n) ∈ lots f s := by
  obtain ⟨x,a,b,c⟩ := (inPaid ..).mp m
  rcases h.2.2.2.2.2.2.1 x a with ⟨e,_⟩ | ⟨j,e,_,g⟩
  · simp [b] at e
  · cases Option.some.inj (e.symm.trans b)
    rwa [←c]


theorem current (h : History f s r) (q : Outstanding.Request) :
    (claim (transfer f.s) r.article = some q ↔
      Outstanding.Current (transfer f.s) f.cut (deal f).events q) ∧
    (claim (fee f.s) r.payment = some q ↔
      Outstanding.Current (fee f.s) f.cut (deal f).events q) := by
  obtain ⟨_,_,d,_,p⟩ := obligations h
  have tr := h.2.1.1.2.2.2.2.2.2.1
  rw [←Outstanding.current_iff,←Outstanding.current_iff]
  exact ⟨Titles.current _ _ _ _ _ d rfl (Nat.zero_lt_succ _) tr (balances h).1,
    Titles.current _ _ _ _ _ (Ne.symm d) rfl p tr (balances h).2⟩

end Dogma.Sale.Parts
