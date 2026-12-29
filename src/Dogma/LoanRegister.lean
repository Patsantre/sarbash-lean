import Dogma.LoanPapers
import Dogma.ReceiptDelay

set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers




def apart (r : Report) (k : Key) :=
  r.mentioned != some k && r.handed != some k && r.delivered != some k && r.claimed != some k

def fresh (r : Report) (rest : List Report) :=
  r.delivered.all (fun k => rest.all (fun t => apart t k)) &&
  r.handed.all (fun k => rest.all (fun t => apart t k))

def Fresh (r : Report) (rest : List Report) :=
  ∀ k, r.delivered = some k ∨ r.handed = some k →
    ∀ t ∈ rest, t.mentioned ≠ some k ∧ t.handed ≠ some k ∧ t.delivered ≠ some k ∧ t.claimed ≠ some k

theorem fresh_iff (r rest) : fresh r rest = true ↔ Fresh r rest := by
  unfold fresh Fresh
  cases r.delivered <;> cases r.handed <;>
    simp [Option.all,List.all_eq_true,apart,and_assoc,or_imp,forall_and]

def timely (r : Report) (rest : List Entry) :=
  r.atReply.all fun t => rest.all fun e => t.earlier e.paid.time

def TimelyReply (r : Report) (rest : List Entry) :=
  ∀ t, r.atReply = some t → ∀ e ∈ rest, t.earlier e.paid.time = true

theorem timely_iff (r rest) : timely r rest = true ↔ TimelyReply r rest := by
  unfold timely TimelyReply
  cases r.atReply <;> simp [Option.all,List.all_eq_true]

private def scan (f : File) (xs : List (Item Delivery)) : List Entry → Option (List Report)
  | [] => some []
  | e :: es => do
    let r ← one f xs e
    let rr ← scan f (xs ++ [e.paid]) es
    if timely r es && fresh r rr then some (r :: rr) else none

inductive Course (f : File) : List (Item Delivery) → List Entry → List Report → Prop where
  | nil (xs) : Course f xs [] []
  | cons {xs e es r rs} :
    ReadAt f xs e r → TimelyReply r es → Fresh r rs →
    Course f (xs ++ [e.paid]) es rs → Course f xs (e :: es) (r :: rs)

private theorem checkedScan (f xs es rs) (ok : scan f xs es = some rs) : Course f xs es rs := by
  induction es generalizing xs rs with
  | nil => simp [scan] at ok; cases ok; exact .nil _
  | cons e es ih =>
    simp only [scan,bind,Option.bind_eq_some] at ok
    obtain ⟨r,a,tail,b,c⟩ := ok
    split at c
    · next h =>
      cases c
      obtain ⟨t,u⟩ := (Bool.and_eq_true ..).mp h
      exact .cons ((one_iff ..).mp a) ((timely_iff ..).mp t) ((fresh_iff ..).mp u) (ih _ _ b)
    · contradiction

private theorem matchedScan (f xs es rs) (ok : Course f xs es rs) : scan f xs es = some rs := by
  induction ok with
  | nil => rfl
  | cons a t u _ ih =>
    simp [scan,(one_iff ..).mpr a,(timely_iff ..).mpr t,(fresh_iff ..).mpr u,ih]



def run (f : File) (xs : List (Item Delivery)) (es : List Entry) :=
  match xs with
  | [] => scan f [] es
  | _::_ => none

theorem run_iff (f xs es rs) : run f xs es = some rs ↔ xs=[] ∧ Course f [] es rs := by
  cases xs with
  | nil => exact ⟨fun h => ⟨rfl,checkedScan _ _ _ _ h⟩,fun h => matchedScan _ _ _ _ h.2⟩
  | cons _ _ => simp [run]

theorem sound (f xs es rs) (ok : run f xs es = some rs) : Course f xs es rs := by
  obtain ⟨rfl,h⟩ := (run_iff ..).mp ok
  exact h

theorem complete (f es rs) (ok : Course f [] es rs) : run f [] es = some rs :=
  (run_iff ..).mpr ⟨rfl,ok⟩

def continueFrom (f : File) (old now : List Entry) := run f [] (old++now)

theorem partition (f old more now rs) :
    continueFrom f old (more++now)=some rs ↔ Course f [] ((old++more)++now) rs := by
  simp [continueFrom,run_iff,List.append_assoc]

def Unused : List Report → Prop
  | [] => True
  | r :: rr => Fresh r rr ∧ Unused rr

theorem noDouble (f xs es rs) (ok : run f xs es = some rs) : Unused rs := by
  have k := sound f xs es rs ok
  clear ok
  induction k with
  | nil => exact True.intro
  | cons _ _ g _ ih => exact ⟨g,ih⟩

theorem anyTwo (f xs es pre r rr k) (ok : run f xs es = some (pre ++ r :: rr))
    (first : r.handed = some k) :
    ∀ z ∈ rr, z.mentioned ≠ some k ∧ z.handed ≠ some k := by
  have a := noDouble _ _ _ _ ok
  clear ok
  induction pre with
  | nil =>
    intro z hz
    have g := a.1 k (.inr first) z hz
    exact ⟨g.1,g.2.1⟩
  | cons _ _ ih => exact ih a.2

theorem neverAgain (f old now pre r rr k)
    (ok : continueFrom f old now = some (pre ++ r :: rr))
    (first : r.delivered=some k) :
    ∀ z ∈ rr, z.mentioned≠some k ∧ z.handed≠some k ∧ z.delivered≠some k ∧ z.claimed≠some k := by
  have a := noDouble f [] (old++now) _ ok
  clear ok
  induction pre with
  | nil => exact a.1 k (.inl first)
  | cons _ _ ih => exact ih a.2



theorem returnedOn (f xs e r k) (ok : one f xs e=some r) (sentBack : r.delivered=some k)
    (a : Receipt.Facts) (z : Receipt.Denial) (m : Receipt.Mode) (c : Receipt.Cause)
    (same : a.scene=scene (history f xs e) r.duty.state e.papers)
    (answer : a.reply=visible f.cut e) (denial : a.statement=some z) (act : z.act=.handBack) :
    Receipt.late a m c=false := by
  obtain ⟨v,q,w⟩ := (seenDelivery _ _ _ _ _ ok).mp sentBack
  obtain ⟨j,h,t,b,g,_⟩ := (received_iff ..).mp w
  have done : Receipt.physical a.scene v=true :=
    (Receipt.physical_iff ..).mpr (by rw [same]; exact ⟨j,h,t,b,g⟩)
  simp [Receipt.late, Receipt.noRefusal a m z v denial act (answer.trans q) done]


def money (f : File) (xs : List (Item Delivery)) (e : Entry) :=
  inspect f.part (history f xs e)

theorem independent (f xs e d r) :
    money f xs {e with papers := d, answer := r} = money f xs e := rfl

theorem paid (f xs e r) (ok : one f xs e = some r) :
    money f xs e = some r.duty.state ∧
    r.duty.state.after.openAmount + e.paid.what.units = r.duty.state.prior.openAmount := by
  have a := (inspect_iff ..).mpr ((one_iff ..).mp ok).1
  exact ⟨a,(reduced _ _ _ a).1⟩

end Dogma.Bilateral.History.Papers
