import Dogma.GroundOutstandingDays




set_option autoImplicit false
namespace Dogma.Overdue.GroundOutstanding
open Period (Case)
open PublicationFile (Papers Statement route)

inductive Timing where
  | byDay
  | precise (publication : Publication → Nat) (special : Nat)

def visible (t : Timing) (s : Moment) (f : Papers) : Papers :=
  match t with
  | .byDay => f
  | .precise pos _ =>
    let xs := f.rates.table.filter (fun q => (Moment.mk q.known (pos q)).through s)
    {f with rates := {f.rates with table := xs}}

theorem publication_iff (pos i s f q) :
    q ∈ (visible (.precise pos i) s f).rates.table ↔
      q ∈ f.rates.table ∧ (q.known < s.day ∨ q.known = s.day ∧ pos q ≤ s.pos) := by
  simp [visible,List.mem_filter,Moment.through_iff]



def timely (t : Timing) (c : Case) (f : Papers) (d : Nat) : Bool :=
  match t with
  | .byDay => true
  | .precise _ i =>
    match f.rates.special with
    | none => true
    | some x =>
      if x.debt = c.book.reason.debt ∧ x.source ≠ .act ∧ x.first ≤ d ∧ d ≤ x.last
      then (Moment.mk x.known i).through c.asOf else true

theorem timely_iff (pos i c f d) :
    timely (.precise pos i) c f d = true ↔
      ∀ x, f.rates.special = some x → x.debt = c.book.reason.debt →
        x.source ≠ .act → x.first ≤ d → d ≤ x.last →
        x.known < c.asOf.day ∨ x.known = c.asOf.day ∧ i ≤ c.asOf.pos := by
  cases a : f.rates.special <;> simp [timely,a,Moment.through_iff]
  rename_i x
  by_cases b : x.debt = c.book.reason.debt <;> by_cases g : x.source = .act <;> simp [b,g] <;> omega

def rate (t : Timing) (c : Case) (f : Papers) : Interest.Schedule :=
  fun d =>
    if timely t c f d then
      PublicationFile.rate c.book.reason.debt c.asOf (visible t c.asOf f) d
    else none

theorem special_same (t s f) :
    (visible t s f).rates.special = f.rates.special := by cases t <;> rfl

def Ordinary (b : Bond) (s : Moment) (f : Papers) (d m : Nat) :=
  f.place.holder = f.rates.forum ∧ f.place.holder.creditor = b.creditor ∧
  f.place.first ≤ d ∧ d ≤ f.place.last ∧ f.place.known.through s = true ∧
  f.place.accepted = .yes ∧ Statement b s f d m ∧ ∀ n, Statement b s f d n → n = m

def Quoted (t : Timing) (c : Case) (f : Papers) (d m : Nat) :=
  let b := c.book.reason.debt
  let s := c.asOf
  timely t c f d = true ∧
  ((route b s.day d f.rates.special = .normal ∧ Ordinary b s (visible t s f) d m) ∨
  ∃ x, f.rates.special = some x ∧ x.debt = b ∧ x.source ≠ .act ∧
    x.first ≤ d ∧ d ≤ x.last ∧ x.known ≤ s.day ∧ d ≤ s.day ∧ x.justified = .yes ∧
    x.rate = m)

theorem rate_iff (t c f d m) : rate t c f d = some m ↔ Quoted t c f d m := by
  simp only [rate,Defects.if_result,Quoted]
  apply and_congr_right
  intro _
  have sp (x : Special) := PublicationFile.special c.book.reason.debt c.asOf.day d f.rates.special x
  have ex : (∃ x, f.rates.special = some x ∧ x.debt = c.book.reason.debt ∧ x.source ≠ .act ∧
      x.first ≤ d ∧ d ≤ x.last ∧ x.known ≤ c.asOf.day ∧ d ≤ c.asOf.day ∧ x.justified = .yes ∧
      x.rate = m) ↔
      ∃ x, route c.book.reason.debt c.asOf.day d f.rates.special = .exceptional x ∧
        x.rate = m := by
    simp only [sp,and_assoc]
  rw [ex]
  cases a : route c.book.reason.debt c.asOf.day d f.rates.special with
  | normal =>
    have g : route c.book.reason.debt c.asOf.day d (visible t c.asOf f).rates.special =
        .normal := by rw [special_same,a]
    simp [PublicationFile.ordinary _ _ _ _ _ g,Ordinary]
  | exceptional x => simp [PublicationFile.rate,special_same,a]
  | unresolved => simp [PublicationFile.rate,special_same,a]


def bill (f : Form) (t : Timing) (v : Injury.Reading) (c : Case)
    (u : Nat → Evidence) (p : Papers) (y : Nat) (w : Nat → Nat) :=
  if ready f c then
    price (principal f v c u) (rate t c p) c.start.day (Period.count c) y w
  else none

def Due (f t v) (c : Case) (u p y w) (n : Nat) :=
  ∃ k, Interest.InterestDue (principal f v c u) (scale y w (rate t c p))
      c.start.day (Period.count c) k ∧
    0 < 10000*y ∧ n*(10000*y) ≤ k + 10000*y/2 ∧ k + 10000*y/2 < (n+1)*(10000*y)

theorem bill_iff (f t v c u p y w n) :
    bill f t v c u p y w = some n ↔ Accepted f c ∧ Due f t v c u p y w n := by
  rw [bill,Defects.if_result,ready_iff,computed,Due]



theorem charge_iff (f t v c u p y w d a k) (pos : 0 < a)
    (charge : daily f v c u d = some a) :
    Interest.One (principal f v c u) (scale y w (rate t c p)) d k ↔
      0 < y ∧ 0 < w d ∧ y % w d = 0 ∧
      ∃ m, Quoted t c p d m ∧ k = a * (m * (y / w d)) := by
  have base := ((Defects.if_result ..).mp charge).2
  change principal f v c u d = some a at base
  simp only [Interest.One,base,Option.some.injEq,Nat.ne_of_gt pos,false_and,false_or,
    exists_eq_left',pos,true_and,scale,Defects.if_result,Option.map_eq_some',rate_iff]
  constructor
  · rintro ⟨_,_,rfl,_,⟨⟨b,g,e⟩,m,r,rfl⟩,u⟩
    exact ⟨b,g,e,m,r,u⟩
  rintro ⟨b,g,e,m,r,u⟩
  exact ⟨a,_,rfl,pos,⟨⟨b,g,e⟩,m,r,rfl⟩,u⟩

theorem priced (f t v c u p y w n) (h : bill f t v c u p y w = some n)
    (d a) (pos : 0 < a) (charge : daily f v c u d = some a) :
    ∃ m, Quoted t c p d m ∧ 0 < w d ∧ y % w d = 0 := by
  obtain ⟨_,_,sum,_⟩ := (bill_iff ..).mp h
  obtain ⟨_,lo,hi,_⟩ := (daily_iff _ _ _ _ _ _ pos).mp charge
  obtain ⟨_,today⟩ := Period.inside _ _ _ _ _ sum d lo (by unfold Period.count; omega)
  obtain ⟨_,b,e,m,r,_⟩ := (charge_iff _ _ _ _ _ _ _ _ _ _ _ pos charge).mp today
  exact ⟨m,r,b,e⟩


theorem original_bill (v c u p y w) :
    bill .original .byDay v c u p y w = Period.bill v c u p y w := by rfl

theorem common_bill (v c u p y w t) (a : Period.ready c = true)
    (b : ready .current c = true) :
    bill .current t v c u p y w = bill .original t v c u p y w := by
  rw [bill,b,bill,ready,a]
  rfl

theorem same_bill (v c u p y w) (target : pair c.book.reason.cause = true)
    (zero : paid c c.fact.evidence.time = 0) :
    bill .current .byDay v c u p y w = Period.bill v c u p y w := by
  rw [bill,unchanged c target zero]
  rfl

theorem old_success_iff (v c u p y w n) (target : pair c.book.reason.cause = true)
    (h : Period.bill v c u p y w = some n) :
    bill .current .byDay v c u p y w = some n ↔
      c.book.reason.cause = .retention ∨ paid c c.fact.evidence.time = 0 := by
  have ok := ((Period.calculated ..).mp h).1
  rw [← overlap c target ok]
  constructor
  · intro a
    exact (ready_iff ..).mpr ((bill_iff ..).mp a).1
  intro a
  rw [common_bill _ _ _ _ _ _ _ ok a,original_bill,h]



theorem new_success_iff (v c u p y w n)
    (h : bill .current .byDay v c u p y w = some n) :
    Period.bill v c u p y w = some n ↔
      ProofOf c.book.reason.cause c.fact.evidence.what c.book.reason.debt.units := by
  have b := (ready_iff ..).mpr ((bill_iff ..).mp h).1
  have ctx := ((current_iff c).mp b).1
  have target : pair c.book.reason.cause = true := by
    simp only [ready,confirms,Bool.and_eq_true] at b
    exact b.2.1
  constructor
  · intro a
    exact ((original_iff c target).mp ((Period.calculated ..).mp a).1).2
  intro r
  have ok := (original_iff c target).mpr ⟨ctx,r⟩
  rw [common_bill _ _ _ _ _ _ _ ok b,original_bill] at h
  exact h

end Dogma.Overdue.GroundOutstanding
