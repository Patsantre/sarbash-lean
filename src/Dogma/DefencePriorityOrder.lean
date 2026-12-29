import Dogma.SecondDemand
import Dogma.PromiseChoice
import Dogma.PleaOffset





set_option autoImplicit false

namespace Dogma.DefencePriority
open Secondary Secondary.Means
abbrev Demand := Instant.Presentation.Demand

structure Record where
  letters : Secondary.History
  account : Means.Account
  counter : Option Offset.Claim
  overlap : Nat := 0
  bars : List Offset.Stop := []
  expires : Option Moment := none
  deriving Repr, DecidableEq

def seen (w : Record) (d : Demand) := Instant.visibleHistory w.letters d.time



def draft (a : Relation) (due : Moment) (w : Record) (d : Demand) (p : Offset.Claim) :
    Offset.Pair :=
  let b := a.debt
  { passive := p
    active := {b := b, term := .on due, bars := w.bars, expiry := w.expires}
    notice := ⟨d.uid, p.b.deal, d.time, ⟨b.creditor, p.b.creditor, b.key, p.b.key,
      min b.units p.b.units, none⟩⟩ }

def offset (a : Relation) (due : Moment) (w : Record) (d : Demand) :=
  match w.counter with
  | none => 0
  | some p => if could a {} (draft a due w d p) d.time then min a.debt.units p.b.units else 0

theorem offset_iff (a due w d n) (pos : 0 < n) :
    n ≤ offset a due w d ↔ ∃ p, w.counter = some p ∧
      SetOff a {} (draft a due w d p) d.time ∧ n ≤ a.debt.units ∧ n ≤ p.b.units := by
  cases h : w.counter with
  | none => simp [offset,h,Nat.ne_of_gt pos]
  | some p =>
    cases e : could a {} (draft a due w d p) d.time <;>
      simp [offset,h,← could_iff,e,Nat.ne_of_gt pos,Nat.le_min]

def resources (a : Relation) (due : Moment) (w : Record) (d : Demand) : Means.Means :=
  ⟨offset a due w d, withdraw a w.account, w.overlap⟩



def linked (a : Relation) (w : Record) (d : Demand) :=
  let b := a.debt
  let h := seen w d
  let s := w.account
  d.deal == b.deal && d.what.sender == b.creditor && d.what.against == a.additional &&
  d.what.debt == b.key && d.what.principalCall == h.request.uid &&
  b.object == .money d.what.currency && decide (0 < d.what.amount) &&
  d.uid != h.request.uid && h.answer.all (Instant.Presentation.apart d) &&
  a.opened.through h.request.time && s.asOf == d.time &&
  s.owner == b.debtor && s.holder == b.creditor && s.debtKey == b.key &&
  s.deal == b.deal && s.currency == d.what.currency

def Linked (a : Relation) (w : Record) (d : Demand) :=
  let h := seen w d
  let s := w.account
  d.deal = a.debt.deal ∧ d.what.sender = a.debt.creditor ∧ d.what.against = a.additional ∧
  d.what.debt = a.debt.key ∧ d.what.principalCall = h.request.uid ∧
  a.debt.object = .money d.what.currency ∧ 0 < d.what.amount ∧
  d.uid ≠ h.request.uid ∧ (∀ r, h.answer = some r → Instant.Presentation.apart d r = true) ∧
  a.opened.through h.request.time = true ∧ s.asOf = d.time ∧
  s.owner = a.debt.debtor ∧ s.holder = a.debt.creditor ∧ s.debtKey = a.debt.key ∧
  s.deal = a.debt.deal ∧ s.currency = d.what.currency

theorem linked_iff (a w d) : linked a w d = true ↔ Linked a w d := by
  cases h : (seen w d).answer <;> simp [linked,Linked,h,Option.all,and_assoc]

def check (v : Reading) (a : Relation) (due : Moment) (w : Record) (d : Demand) :=
  let h := seen w d
  if linked a w d then
    assess v a due d.time h (some ⟨h.request.uid,d.time,a.debt.units,resources a due w d⟩)
  else none

def admits (v : Reading) (a : Relation) (due : Moment) (w : Record) (d : Demand) :=
  (check v a due w d).any fun z => decide (d.what.amount ≤ z.maySeek)

def First (a : Relation) (due : Moment) (h : Secondary.History) (t : Moment) :=
  Established .citation a t ∧ addressed a due t h.request = true ∧
  ∀ r, h.answer = some r → valid h.request r = true

theorem scheduleBound (h : Secondary.History) (t : Moment)
    (ok : ∀ r, h.answer = some r → valid h.request r = true) :
    schedule .receipt h t ≤ h.request.what.amount := by
  unfold schedule
  split
  · exact Nat.le_refl _
  unfold denied
  cases e : h.answer with
  | none => exact Nat.zero_le _
  | some r =>
    have b := ((valid_iff ..).mp (ok r e)).2.2.2.2.2.1
    simp only
    split <;> omega

theorem check_iff (v a due w d z) :
    check v a due w d = some z ↔
    let h := seen w d
    let k := schedule .receipt h d.time
    let m := resources a due w d
    Linked a w d ∧ First a due h d.time ∧ admissible m = true ∧
    z.debt = a.debt.units ∧ z.eligible = k ∧ z.accessible = min k (union m) ∧
    z.maySeek = min a.bound (access v k (union m)) := by
  simp only [check,linked_iff]
  split
  · rename_i l
    simp [assess_iff,review_iff,First,← linked_iff,l,and_assoc]
    intro _ a₂ a₃ _ _ _ _ _
    exact Nat.le_trans (scheduleBound _ d.time a₃) ((addressed_iff ..).mp a₂).2.2.2.2.2.1
  · rename_i l
    simp [← linked_iff,l]

def Trigger (h : Secondary.History) (d : Demand) :=
  (∃ last, h.request.what.deadline = some last ∧ last.earlier d.time = true ∧
    ¬∃ r u, h.answer = some r ∧ r.what.received = some u ∧ u.through last = true) ∨
  (∃ r u, h.answer = some r ∧ r.what.received = some u ∧ u.earlier d.time = true ∧
    d.what.amount ≤ r.what.refused)


def Margin (v : Reading) (asked eligible direct : Nat) :=
  (v = .uncovered ∧ asked + direct ≤ eligible) ∨ (v = .exhaust ∧ direct = 0) ∨
  (v = .complete ∧ direct < eligible)

def Open (v : Reading) (a : Relation) (due : Moment) (w : Record) (d : Demand) :=
  let h := seen w d
  let m := resources a due w d
  Linked a w d ∧ First a due h d.time ∧ admissible m = true ∧
  d.what.amount ≤ a.bound ∧ d.what.amount ≤ h.request.what.amount ∧ Trigger h d ∧
  Margin v d.what.amount (schedule .receipt h d.time) (union m)

theorem admits_iff (v a due w d) : admits v a due w d = true ↔ Open v a due w d := by
  have any (q : Option Assessment) :
      q.any (fun z => decide (d.what.amount ≤ z.maySeek)) = true ↔
        ∃ z, q = some z ∧ d.what.amount ≤ z.maySeek := by
    cases q <;> simp [Option.any]
  rw [admits,any]
  let h := seen w d
  let k := schedule .receipt h d.time
  let m := resources a due w d
  constructor
  · rintro ⟨z,p,u⟩
    obtain ⟨l,f,b,_,_,_,e⟩ := (check_iff ..).mp p
    rw [e,Nat.le_min] at u
    have pos := l.2.2.2.2.2.2.1
    obtain ⟨le,r⟩ := (size _ _ _ _ pos).mp u.2
    have j := Nat.le_trans le (scheduleBound _ d.time f.2.2)
    exact ⟨l,f,b,u.1,j,(schedule_iff .receipt h d.time _ j pos).mp le,r⟩
  · rintro ⟨l,f,b,u,j,g,r⟩
    have pos := l.2.2.2.2.2.2.1
    refine ⟨⟨a.debt.units,k,min k (union m),min a.bound (access v k (union m))⟩,
      (check_iff ..).mpr ⟨l,f,b,rfl,rfl,rfl,rfl⟩,?_⟩
    exact Nat.le_min.mpr ⟨u,(size _ _ _ _ pos).mpr
      ⟨(schedule_iff .receipt h d.time _ j pos).mpr g,r⟩⟩

theorem strictTime {v a due w d} (g : Open v a due w d) : due.earlier d.time = true := by
  obtain ⟨_,_,_,_,_,_,x,y,_⟩ := (addressed_iff ..).mp g.2.1.2.1
  simp only [Moment.through_iff,Moment.before_iff] at x y ⊢
  omega

theorem fullBlock (v a due w d)
    (full : a.debt.units ≤ offset a due w d ∨ a.debt.units ≤ withdraw a w.account) :
    admits v a due w d = false := by
  rw [← Bool.not_eq_true,admits_iff]
  rintro ⟨l,f,b,_,_,_,g⟩
  have pos := l.2.2.2.2.2.2.1
  have le := Nat.le_trans (scheduleBound _ d.time f.2.2)
    ((addressed_iff ..).mp f.2.1).2.2.2.2.2.1
  obtain ⟨x,y,_⟩ := (range (resources a due w d) (union (resources a due w d))).mp ⟨b,rfl⟩
  change _ ≤ (resources a due w d).setoff ∨ _ ≤ (resources a due w d).direct at full
  have live : 0 < a.debt.units := f.1.2.2.2.2.1
  unfold Margin at g
  omega




theorem fullStay (v a due w d) (pos : 0 < a.debt.units) :
    (∃ p, w.counter = some p ∧ SetOff a {} (draft a due w d p) d.time ∧
      a.debt.units ≤ p.b.units) ↔
    let c := offset a due w d
    let z := Personal.Stop.sized .balance v .mayFile a.bound a.debt.units c
    c = a.debt.units ∧ z.debt = a.debt.units ∧ z.withheld = min a.bound a.debt.units ∧
    admits v a due w d = false := by
  have cut := offset_iff a due w d _ pos
  simp only [Nat.le_refl,true_and] at cut
  rw [← cut]
  constructor
  · intro h
    have max : offset a due w d ≤ a.debt.units := by
      unfold offset
      cases w.counter with
      | none => exact Nat.zero_le _
      | some p => simp only; split <;> omega
    have eq := Nat.le_antisymm max h
    refine ⟨eq,rfl,?_,fullBlock _ _ _ _ _ (Or.inl h)⟩
    have cleared := (endpoints v _ _).2.1 h
    simp [Personal.Stop.sized,cleared]
  · exact fun h => Nat.le_of_eq h.1.symm

end Dogma.DefencePriority
