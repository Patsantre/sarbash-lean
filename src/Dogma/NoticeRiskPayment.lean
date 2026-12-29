import Dogma.NoticeRisk




set_option autoImplicit false
namespace Dogma.Cession.NoticeRisk
open Bank (Placement)
open Bank.Whole (Range Rooms range represents)
open Forward (Pay)

def retained (x : Placement) := x.r.b.units - x.bargain.quantity

theorem parties {x t} (h : Ready x t) :
    Matches x.r x.m ∧ retained x + x.bargain.quantity = x.r.b.units ∧
      0 < x.bargain.quantity ∧ x.r.b.object = .money x.unit := by
  obtain ⟨⟨s,k⟩,_⟩ := h
  obtain ⟨a,b,_⟩ := Bank.parts _ _ _ k
  obtain ⟨u,_,_,_,_,_,m,_,_,_,positive,_⟩ := (Bank.place_iff ..).mp k
  change 0 < min x.r.b.units x.bargain.quantity at positive
  exact ⟨m,by unfold retained; omega,by omega,u⟩


def Payment (x : Placement) (p : Pay) :=
  Ready x p.time ∧ p.uid ≠ x.m.id ∧
  Qualifies {x.r.b with creditor := p.what.recipient} p ∧ p.what.units ≤ x.r.b.units ∧
    (p.what.recipient = x.m.old ∨
      p.what.recipient = x.m.next ∧ p.what.units ≤ x.bargain.quantity)

def accepts (x : Placement) (p : Pay) :=
  (Bank.place x x.m.date).isSome && x.m.date.earlier p.time && p.uid != x.m.id &&
  {x.r.b with creditor := p.what.recipient}.direct p && decide (p.what.units ≤ x.r.b.units) &&
    (p.what.recipient == x.m.old ||
      (p.what.recipient == x.m.next && decide (p.what.units ≤ x.bargain.quantity)))

theorem accepts_iff (x p) : accepts x p = true ↔ Payment x p := by
  cases h : Bank.place x x.m.date <;>
    simp [accepts, Payment, Ready, h, direct_iff, and_assoc]



theorem proper_iff {x p} (h : Payment x p) :
    Qualifies (Forward.dest x.r x.m) p ↔ p.what.recipient = x.m.next := by
  have q := h.2.2.1
  constructor
  · intro k
    exact k.2.2.1.2.1.symm
  · intro k
    rw [k] at q
    exact q

def capacities (x : Placement) (p : Pay) (f : Post) : Rooms :=
  if p.what.recipient = x.m.next then ⟨0,x.bargain.quantity⟩
  else ⟨retained x, if Mail.seen f.box p.time x.m then 0 else x.bargain.quantity⟩

def book (x : Placement) (p : Pay) (f : Post) : Option Range := do
  guard (accepts x p && (p.what.recipient == x.m.next || complete x.m p.time f))
  return range (capacities x p f) p.what.units

theorem book_iff (x p f r) : book x p f = some r ↔
    Payment x p ∧ (p.what.recipient = x.m.next ∨ Settled x.m p.time f) ∧
    range (capacities x p f) p.what.units = r := by
  by_cases a : p.what.recipient = x.m.next <;> simp [a,book,guard,accepts_iff,complete_iff,and_assoc]

theorem open_iff {x p} (h : Payment x p) (f : Post) :
    book x p f = none ↔ p.what.recipient = x.m.old ∧ ¬ Settled x.m p.time f := by
  have ne := (parties h.1).1.2.2.2.2.1
  rcases h.2.2.2.2 with old | ⟨new,_⟩
  · simp [book,guard,accepts_iff,h,old,ne,complete_iff,Bool.eq_false_iff]
  · simp [book,guard,accepts_iff,h,new,Ne.symm ne]


def SplitPayment (x : Placement) (p : Pay) (f : Post) (u n : Nat) :=
  Payment x p ∧
    ((p.what.recipient = x.m.next ∧ u = 0 ∧ n = p.what.units) ∨
     (p.what.recipient = x.m.old ∧ Settled x.m p.time f ∧
       ((Prior x.m p.time f ∧ u = min (retained x) p.what.units ∧ n = 0) ∨
        (SilentAt x.m p.time f ∧ u ≤ retained x ∧ n ≤ x.bargain.quantity ∧ u+n = p.what.units))))

theorem exclusive {m t f} (a : Prior m t f) : ¬ SilentAt m t f := by
  rw [silent_iff]
  have h := Mail.Fiction.noticed (b:=f.box) (m:=m) (t:=t) ((prior_iff ..).mp a)
  simp [h]

theorem splits_iff (x p f u n) :
    (∃ r, book x p f = some r ∧ represents r u n) ↔ SplitPayment x p f u n := by
  simp only [book_iff, SplitPayment, ← and_assoc, exists_and_left, exists_eq_left]
  by_cases h : Payment x p
  · have sum := (parties h.1).2.1
    have diff := (parties h.1).1.2.2.2.2.1
    obtain ⟨cap,who⟩ := h.2.2.2
    rcases who with old | ⟨new,capN⟩
    · simp only [h,true_and,old,diff,false_or,capacities,if_neg,represents,range]
      by_cases resolved : Settled x.m p.time f
      · rcases resolved.2.2 with w | w
        · have notPrior : ¬ Prior x.m p.time f := fun a => exclusive a w
          simp [resolved, w, notPrior, (silent_iff ..).mp w]
          omega
        · have seen := Mail.Fiction.noticed (b:=f.box) (m:=x.m) (t:=p.time) ((prior_iff ..).mp w)
          simp [resolved,w,exclusive w,seen]
          omega
      · simp [resolved]
    · simp [h,new,Ne.symm diff,capacities,represents,range]
      omega
  · simp [h]


def least (r : Range) := r.effective - r.highOld
def most (r : Range) := r.effective - r.lowOld
def balance (x : Placement) (r : Range) := x.bargain.quantity - least r

theorem limits {x p f r} (h : book x p f = some r) (n : Nat) :
    (∃ u, SplitPayment x p f u n) ↔ least r ≤ n ∧ n ≤ most r := by
  have fixed (u : Nat) : SplitPayment x p f u n ↔ represents r u n := by
    rw [← splits_iff]
    simp [h]
  simp only [fixed]
  obtain ⟨_,_,rfl⟩ := (book_iff ..).mp h
  simp only [represents,least,most,range]
  constructor
  · rintro ⟨u,a⟩
    omega
  · intro v
    exact ⟨min p.what.units ((capacities x p f).old + (capacities x p f).fresh) - n,by omega⟩

theorem account {x p f r} (h : book x p f = some r) :
    r.highOld + least r + r.unapplied = p.what.units ∧
    least r + balance x r = x.bargain.quantity ∧
    (p.what.recipient = x.m.next → least r = p.what.units ∧ r.highOld = 0) ∧
    (p.what.recipient = x.m.old → r.highOld = min (retained x) p.what.units ∧
      (Prior x.m p.time f → least r = 0) ∧
      (SilentAt x.m p.time f → least r = p.what.units - retained x ∧
        most r = min p.what.units x.bargain.quantity)) := by
  obtain ⟨q,known,rfl⟩ := (book_iff ..).mp h
  have sum := (parties q.1).2.1
  have ne := (parties q.1).1.2.2.2.2.1
  obtain ⟨cap,who⟩ := q.2.2.2
  rcases who with old | ⟨new,capN⟩
  · have k := known.resolve_left (fun e => ne (old.symm.trans e))
    rcases k.2.2 with s | s
    · simp [old,ne,least,balance,most,range,capacities,s,(silent_iff ..).mp s,
        show ¬ Prior x.m p.time f from fun a => exclusive a s]
      omega
    · have seen := Mail.Fiction.noticed (b:=f.box) (m:=x.m) (t:=p.time) ((prior_iff ..).mp s)
      simp [old,ne,least,balance,range,capacities,s,exclusive s,seen]
      omega
  · simp [new,Ne.symm ne,least,balance,range,capacities]
    omega




def difference (x : Placement) (p : Pay) (f g : Post) : Option Nat := do
  let actual ← book x p f
  let alternative ← book x p g
  return balance x alternative - balance x actual

theorem compare_iff {x p f g} (gOk : Settled x.m p.time g) (early : Prior x.m p.time g)
    (n : Nat) :
    difference x p f g = some n ↔ Payment x p ∧
      ((p.what.recipient = x.m.next ∧ n = 0) ∨
       (p.what.recipient = x.m.old ∧ Settled x.m p.time f ∧
         ((Prior x.m p.time f ∧ n = 0) ∨
          (SilentAt x.m p.time f ∧ n + min (retained x) p.what.units = p.what.units)))) := by
  by_cases paid : Payment x p
  · have alt := (book_iff x p g _).mpr ⟨paid,.inr gOk,rfl⟩
    have b := account alt
    rcases paid.2.2.2.2 with old | ⟨new,_⟩
    · have ne : p.what.recipient ≠ x.m.next := by
        rw [old]
        exact (parties paid.1).1.2.2.2.2.1
      by_cases ok : Settled x.m p.time f
      · have act := (book_iff x p f _).mpr ⟨paid,.inr ok,rfl⟩
        obtain ⟨_,ab,_,aw⟩ := account act
        have zero := (b.2.2.2 old).2.1 early
        simp only [difference, act, alt, Option.some_bind, pure, Option.some.injEq]
        rcases ok.2.2 with s | s
        · have k := ((aw old).2.2 s).1
          have no : ¬ Prior x.m p.time f := fun a => exclusive a s
          simp [paid,old,(parties paid.1).1.2.2.2.2.1,ok,no,s]
          omega
        · have k := (aw old).2.1 s
          simp [paid,old,(parties paid.1).1.2.2.2.2.1,ok,s,exclusive s]
          omega
      · have bad : book x p f = none := by
          cases w : book x p f with
          | none => rfl
          | some r => exact (ok (((book_iff ..).mp w).2.1.resolve_left ne)).elim
        simp [difference,bad,ne,ok]
    · have act := (book_iff x p f _).mpr ⟨paid,.inl new,rfl⟩
      have ne : p.what.recipient ≠ x.m.old := by
        rw [new]
        exact Ne.symm (parties paid.1).1.2.2.2.2.1
      have v := ((account act).2.2.1 new).1
      have u := (b.2.2.1 new).1
      simp [difference,act,alt,balance,u,v,paid,ne,new,Ne.symm (parties paid.1).1.2.2.2.2.1,eq_comm]
  · have bad : book x p f = none := by
      cases w : book x p f with
      | none => rfl
      | some r => exact (paid ((book_iff ..).mp w).1).elim
    simp [difference,bad,paid]

theorem causal_iff {x p f z who d} (ok : inspect x p.time f = some z)
    (timely : Timely x.m p.time who d) (n : Nat) (pos : 0 < n) :
    difference x p f (add f x.m who d) = some n ↔
      Payment x p ∧ z.bearer = some x.m.next ∧ p.what.recipient = x.m.old ∧
      retained x + n = p.what.units := by
  have s := ((inspect_iff ..).mp ok).2.1
  obtain ⟨a,b⟩ := notice s timely
  rw [compare_iff a b,risk_iff ok]
  simp [s,Nat.ne_of_gt pos]
  intro _
  rw [and_left_comm]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  omega

theorem preventable {x p f z} (ok : inspect x p.time f = some z) (pay : Payment x p) :
    (∃ n, difference x p f (add f x.m x.m.next x.m.date) = some n ∧ 0 < n ∧
      n ≤ x.bargain.quantity ∧ n ≤ p.what.units) ↔
    z.bearer = some x.m.next ∧ p.what.recipient = x.m.old ∧ retained x < p.what.units := by
  have k : Timely x.m p.time x.m.next x.m.date :=
    ⟨.inr rfl,by simp [Moment.through],pay.1.2⟩
  constructor
  · rintro ⟨n,h,hn,_⟩
    obtain ⟨_,r,o,v⟩ := (causal_iff ok k n hn).mp h
    exact ⟨r,o,by omega⟩
  · rintro ⟨r,o,lt⟩
    have bound := (parties pay.1).2.1
    have cap := pay.2.2.2.1
    have pos : 0 < p.what.units - retained x := by omega
    exact ⟨_,(causal_iff ok k _ pos).mpr ⟨pay,r,o,by omega⟩,pos,by omega,by omega⟩



theorem direct {x p} (h : Payment x p) (q : p.what.recipient = x.m.next) (f g : Post) :
    book x p f = book x p g ∧ difference x p f g = some 0 := by
  have a := (book_iff x p f _).mpr ⟨h,.inl q,rfl⟩
  have b := (book_iff x p g _).mpr ⟨h,.inl q,rfl⟩
  simp [difference,a,b,capacities,q]

end Dogma.Cession.NoticeRisk
