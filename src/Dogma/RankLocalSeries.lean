import Dogma.RankLocal




set_option autoImplicit false

namespace Dogma.Rank.Local
open Series (Measure Entry Book Report visible consume Sequence zero showBook state total)

def live (c : Pact) := quoted c && !c.debtorAssent && Foreign.money c.junior.object &&
  decide (0 < c.junior.units ∧ 0 < c.senior.units)

def Current (c : Pact) :=
  BankPair c ∧ c.debtorAssent = false ∧ (∃ n, c.junior.object = .money n) ∧
  0 < c.junior.units ∧ 0 < c.senior.units

theorem live_iff (c) : live c = true ↔ Current c := by
  simp [live,Current,quoted_iff,Foreign.money_iff,and_assoc]

def read (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :=
  let xs := visible es t
  if live c && Trace.ordered (xs.map Entry.cash) then consume v c zero xs else none

def Recorded (v : Measure) (c : Pact) (xs : List Entry) (b : Book) :=
  Current c ∧ Trace.Admissible (xs.map Entry.cash) ∧ Sequence v c zero xs b

theorem read_iff (v c es t b) :
    read v c es t = some b ↔ Recorded v c (visible es t) b := by
  simp only [read,Recorded,guarded,Bool.and_eq_true,live_iff,Trace.ordered_iff,
    Series.sequence_iff,and_assoc]

def result (v : Measure) (c : Pact) (es : List Entry) (t : Moment) :=
  (read v c es t).map (showBook c)

theorem inactive (c : Pact) (v es t) (h : c.debtorAssent = true ∨
    c.junior.units = 0 ∨ c.senior.units = 0) : result v c es t = none := by
  rcases h with h|h|h <;> simp [result,read,live,h]

theorem accurate {v c xs b} (h : Recorded v c xs b) : Series.Accurate v c b := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,legal,_⟩,_⟩,_,seq⟩ := h
  have propagate {a ys z} (s : Sequence v c a ys z) :
      Series.Accurate v c a → Series.Accurate v c z := by
    induction s with
    | done => exact id
    | next ok _ ih => exact fun k => ih (Series.step _ _ _ _ legal k ok)
  exact propagate seq (Series.beginAt ..)

def separate (s : Split) : List Entry → Nat
  | [] => 0
  | e::es => (if e.fromReceipt.isNone then s.owed e.cash.what.units else 0) + separate s es

def due (v : Measure) (s : Split) (xs : List Entry) : Nat :=
  match v with
  | .account => s.owed (total Option.isNone xs)
  | .payment => separate s xs

theorem paymentSum {c a xs b} (h : Sequence .payment c a xs b) :
    b.reserved = a.reserved + separate c.terms xs := by
  induction h with
  | done => simp [separate]
  | @next a e es b _ _ ih =>
    cases g : e.fromReceipt <;>
      simpa [separate,Series.enter,Series.addDue,g,Nat.add_assoc] using ih

theorem amounts {v c xs b} (h : Recorded v c xs b) :
    b.paid = total Option.isNone xs ∧ b.moved = total Option.isSome xs ∧
    b.reserved = due v c.terms xs ∧
    ∀ i, b.drawn i = total (fun q => q == some i) xs ∧ b.drawn i ≤ b.limit i := by
  obtain ⟨p,m,w⟩ := Series.counted h.2.2
  simp only [zero,Nat.zero_add] at p m w
  have a := accurate h
  refine ⟨p,m,?_,fun i => ⟨w i,a.2.2.2.2.1 i⟩⟩
  cases v with
  | account => rw [a.2.2.2.2.2 rfl,p]; rfl
  | payment => simpa [zero,due] using paymentSum h.2.2

theorem balance {v c xs b} (h : Recorded v c xs b) :
    Balanced c.junior.units c.senior.units (total Option.isNone xs) (due v c.terms xs)
      (total Option.isSome xs) (state c b) := by
  obtain ⟨p,r,m,s,_⟩ := accurate h
  obtain ⟨x,y,z,_⟩ := amounts h
  simp only [Balanced,state]
  omega



def Specifies (v : Measure) (c : Pact) (xs : List Entry) (z : Report) :=
  Balanced c.junior.units c.senior.units (total Option.isNone xs) (due v c.terms xs)
    (total Option.isSome xs) z.ledger ∧
  z.transferable = min z.ledger.seniorOpen z.ledger.toForward ∧
  (∀ n, z.feasible = some n ↔ due v c.terms xs + n = c.senior.units) ∧
  z.successor = if total Option.isSome xs = 0 then none else some (resulting c z.ledger)

private theorem option_unique {a b : Option Nat}
    (h : ∀ n, a = some n ↔ b = some n) : a = b := by
  cases a with
  | some m => exact ((h m).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some n => exact (h n).mpr rfl

theorem report_iff {v c xs b} (h : Recorded v c xs b) (z : Report) :
    showBook c b = z ↔ Specifies v c xs z := by
  have bal := balance h
  have moved := bal.2.2.2.2
  have possible (n : Nat) :
      completion (state c b) = some n ↔ due v c.terms xs + n = c.senior.units := by
    rw [completion_iff]
    unfold Balanced at bal
    omega
  constructor
  · rintro rfl
    refine ⟨bal,rfl,possible,?_⟩
    simp only [showBook,moved]
  · rcases z with ⟨s,k,f,w⟩
    rintro ⟨law,r,u,g⟩
    have eq : state c b = s :=
      Option.some.inj (((allocation_iff ..).mpr bal).symm.trans ((allocation_iff ..).mpr law))
    have eq' : completion (state c b) = f :=
      option_unique (fun n => (possible n).trans (u n).symm)
    subst s
    simp only at r g
    simp [showBook,r,g,eq',moved]

theorem result_iff (v c es t z) : result v c es t = some z ↔
    (∃ b, Recorded v c (visible es t) b) ∧ Specifies v c (visible es t) z := by
  simp only [result,Option.map_eq_some',read_iff]
  constructor
  · rintro ⟨b,h,k⟩
    exact ⟨⟨b,h⟩,(report_iff h _).mp k⟩
  · rintro ⟨⟨b,h⟩,k⟩
    exact ⟨b,h,(report_iff h _).mpr k⟩

theorem exactlyOnce (v c es t z) (h : result v c es t = some z) :
    let xs := visible es t
    z.ledger.juniorOpen + total Option.isNone xs = c.junior.units ∧
    z.ledger.titleMoved = total Option.isSome xs ∧
    z.ledger.seniorOpen + z.ledger.titleMoved = c.senior.units ∧
    z.ledger.toForward + z.ledger.titleMoved = due v c.terms xs ∧
    (z.successor = none ↔ total Option.isSome xs = 0) ∧
    ∀ k, z.successor = some k ↔ 0 < total Option.isSome xs ∧
      k = {c.senior with
        creditor:=c.junior.creditor, units:=total Option.isSome xs,
        source:=c.serial,basis:=.assignment} := by
  obtain ⟨_,⟨_,p,d,s,m⟩,_,_,w⟩ := (result_iff ..).mp h
  refine ⟨p,m,s,by rw [m,d],?_,?_⟩
  · rw [w]; split <;> simp_all
  · intro k
    rw [w]
    split
    · next g => simp [g]
    · next g => simp [resulting,m,Nat.pos_of_ne_zero g,eq_comm]

theorem achievable (v c es t z) (h : result v c es t = some z) :
    z.transferable = min z.ledger.seniorOpen z.ledger.toForward ∧
    (∀ n, z.feasible = some n ↔ due v c.terms (visible es t) + n = c.senior.units) ∧
    (z.feasible = none ↔ c.senior.units < due v c.terms (visible es t)) := by
  obtain ⟨_,_,k,f,_⟩ := (result_iff ..).mp h
  refine ⟨k,f,?_⟩
  constructor
  · intro e
    by_cases a : c.senior.units < due v c.terms (visible es t)
    · exact a
    · have g := (f (c.senior.units - due v c.terms (visible es t))).mpr (by omega)
      rw [e] at g
      contradiction
  · intro g
    cases u : z.feasible with
    | none => rfl
    | some a => have := (f a).mp u; omega

theorem within {v c a xs b} (h : Sequence v c a xs b) :
    ∀ e ∈ xs, Series.Within c e := by
  induction h with
  | done => simp
  | next ok _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|k
    · exact ok.1
    · exact ih e k



theorem uniqueCut (pre : List Entry) (e : Entry) (post : List Entry)
    (h : Trace.Admissible ((pre ++ e::post).map Entry.cash)) :
    (∀ a ∈ pre, a.cash.uid ≠ e.cash.uid ∧ a.cash.time.earlier e.cash.time = true) ∧
    (∀ a ∈ post, e.cash.uid ≠ a.cash.uid ∧ e.cash.time.earlier a.cash.time = true) := by
  induction pre with
  | nil =>
    cases h with
    | cons _ _ _ sep =>
      refine ⟨by simp,fun a m => ?_⟩
      have k := sep a.cash (List.mem_map.mpr ⟨a,m,rfl⟩)
      exact ⟨k.1,(Moment.before_iff ..).mpr k.2⟩
  | cons x xs ih =>
    cases h with
    | cons _ _ tail sep =>
      obtain ⟨l,r⟩ := ih tail
      refine ⟨?_,r⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|u
      · have k := sep e.cash (List.mem_map.mpr ⟨e,Joint.append.mpr
          (.inr (List.mem_cons_self ..)),rfl⟩)
        exact ⟨k.1,(Moment.before_iff ..).mpr k.2⟩
      · exact l a u

theorem uniqueEntry {xs : List Entry} (h : Trace.Admissible (xs.map Entry.cash))
    {e f : Entry} (a : e ∈ xs) (b : f ∈ xs) (k : e.cash.uid = f.cash.uid) : e = f := by
  induction xs with
  | nil => cases a
  | cons x xs ih =>
    cases h with
    | cons _ _ tail sep =>
      rcases List.mem_cons.mp a with rfl|i <;> rcases List.mem_cons.mp b with rfl|j
      · rfl
      · exact False.elim ((sep f.cash (List.mem_map.mpr ⟨f,j,rfl⟩)).1 k)
      · exact False.elim ((sep e.cash (List.mem_map.mpr ⟨e,i,rfl⟩)).1 k.symm)
      · exact ih tail i j

theorem origin {v c es t z} (h : result v c es t = some z)
    (pre post : List Entry) (e : Entry) (i : Key)
    (cut : visible es t = pre ++ e::post) (send : e.fromReceipt = some i) :
    Qualifies (Series.bank c i) e.cash ∧
    ∃ x ∈ pre, x.fromReceipt = none ∧ x.cash.uid = i ∧ Qualifies c.junior x.cash ∧
      x.cash.time.earlier e.cash.time = true ∧
      ∀ y ∈ visible es t, y.cash.uid = i → y = x := by
  obtain ⟨⟨b,_,ord,seq⟩,_⟩ := (result_iff ..).mp h
  rw [cut] at ord seq ⊢
  obtain ⟨x,m,a,k⟩ := (Series.antecedent pre seq send).resolve_left (Nat.not_lt_zero _)
  have xm : x ∈ pre ++ e::post := Joint.append.mpr (.inl m)
  have em : e ∈ pre ++ e::post := Joint.append.mpr (.inr (List.mem_cons_self ..))
  have pay := within seq e em
  have recpt := within seq x xm
  refine ⟨?_,x,m,a,k,?_,((uniqueCut _ _ _ ord).1 x m).2,?_⟩
  · simpa [Series.Within,send] using pay
  · simpa [Series.Within,a] using recpt
  · exact fun y ym g => uniqueEntry ord ym xm (g.trans k.symm)

theorem noDouble {v c es t z} (h : result v c es t = some z)
    {e f : Entry} {i j : Key} (a : e ∈ visible es t) (b : f ∈ visible es t)
    (same : e.cash.uid = f.cash.uid) (u : e.fromReceipt = some i) (w : f.fromReceipt = some j) :
    e = f ∧ i = j ∧ ∃ book, read v c es t = some book ∧
      total (fun q => q == some i) (visible es t) = book.drawn i ∧
      book.drawn i ≤ book.limit i := by
  obtain ⟨⟨book,rec⟩,_⟩ := (result_iff ..).mp h
  have eq := uniqueEntry rec.2.1 a b same
  subst f
  have per := (amounts rec).2.2.2 i
  exact ⟨rfl,Option.some.inj (u.symm.trans w),book,(read_iff ..).mpr rec,per.1.symm,per.2⟩

theorem live_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) : live c = Series.live c := by
  rw [live,quoted_eq h]; rfl

theorem read_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) (v es t) :
    read v c es t = Series.read v c es t := by rw [read,live_eq h]; rfl

theorem result_eq {c : Pact} (h : c.junior.key ≠ c.senior.key) (v es t) :
    result v c es t = Series.result v c es t := by rw [result,read_eq h]; rfl

end Dogma.Rank.Local
