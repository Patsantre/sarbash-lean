import Dogma.DefenceTogetherProof





set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.PartialShield
open Arrangement Arrangement.Source Portion Fraction
open Fraction.Parallel (Cash)
open Transfer.SuretyOutcome (Cover Joint)

structure Input where
  c : Cover
  a : Joint
  h : History
  x : Filing
  w : Basis
  v : View
  r : Item Bond
  p : Dossier
  k : Cut

structure Band where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq


structure Point where
  ref : Reference
  receipt : Key
  d : Defect
  part : Option Band
  deriving Repr, DecidableEq

def Point.flag (g : Point) : Evidence := if g.part.isSome then .no else .yes

def Located (i : Input) (b : Bond) (g : Point) :=
  g.ref = reference i.c i.h.raw ∧ g.receipt = i.a.actual.uid ∧
  g.d ∈ i.h.raw.issues ∧ ∀ s, g.part = some s →
    s.lo < s.hi ∧ s.hi ≤ b.units ∧ s.hi - s.lo < b.units

def located (i : Input) (b : Bond) (g : Point) :=
  g.ref == reference i.c i.h.raw && g.receipt == i.a.actual.uid &&
  decide (g.d ∈ i.h.raw.issues) && g.part.all (fun s =>
    decide (s.lo < s.hi ∧ s.hi ≤ b.units ∧ s.hi - s.lo < b.units))

theorem located_iff (i b g) : located i b g = true ↔ Located i b g := by
  cases h : g.part <;> simp [located,Located,h,Option.all,and_assoc]


def Valid (i : Input) (g : Point) (b : Bond) :=
  Registered i.c i.h ∧ Presented i.c i.h.raw i.x ∧ Later i.c i.a i.h.raw i.r ∧
  Title i.c i.a i.h b ∧ Located i b g ∧
  i.p.ref = reference i.c i.h.raw ∧ i.p.issue = g.d ∧ i.p.whole = g.flag ∧
  i.p.complete = .yes ∧ {b with units := i.r.what.units} = i.r.what ∧
  0 < i.r.what.units ∧ Parallel.Checked i.a i.h i.r i.p b

def inspect (i : Input) (g : Point) : Option Bond :=
  if registered i.c i.h = true ∧ i.x = filing i.c i.h.raw ∧ Later i.c i.a i.h.raw i.r then
    (Portion.review i.c i.a (before i.c i.h) i.w i.v).bind fun y =>
      let b := y.title.successor
      if located i b g = true ∧ i.p.ref = reference i.c i.h.raw ∧
         i.p.issue = g.d ∧ i.p.whole = g.flag ∧ i.p.complete = .yes ∧
         {b with units := i.r.what.units} = i.r.what ∧ 0 < i.r.what.units ∧
         Parallel.matchesBook i.a i.h i.r i.p b = true then some b else none
  else none

theorem inspect_iff (i g b) : inspect i g = some b ↔ Valid i g b := by
  unfold inspect
  split
  · next e =>
    have reg := (registered_iff ..).mp e.1
    have pre := (filing_iff ..).mp e.2.1
    simp only [Option.bind_eq_some,Valid,and_iff_right reg,and_iff_right pre,
      and_iff_right e.2.2,← AfterPayment.title_iff reg i.a i.w i.v b]
    constructor
    · rintro ⟨y,h,t⟩
      split at t
      · next z =>
        cases t
        exact ⟨⟨y,h,rfl⟩,(located_iff ..).mp z.1,z.2.1,z.2.2.1,z.2.2.2.1,
          z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,
          (Parallel.matches_iff ..).mp z.2.2.2.2.2.2.2⟩
      · contradiction
    rintro ⟨⟨y,h,rfl⟩,m,u,d,f,k,r,q,l⟩
    exact ⟨y,h,if_pos ⟨(located_iff ..).mpr m,u,d,f,k,r,q,(Parallel.matches_iff ..).mpr l⟩⟩
  · next e =>
    exact ⟨fun t => by contradiction, fun t =>
      (e ⟨(registered_iff ..).mpr t.1,(filing_iff ..).mpr t.2.1,t.2.2.1⟩).elim⟩

theorem title {i g b} (e : Valid i g b) :
    b = {i.c.original with creditor := i.c.i.surety, units := OriginalReceipt.booked i.c i.a} ∧
    i.h.raw.stop = i.a.actual.time ∧
    i.a.actual.what.giver = i.c.i.surety ∧ i.a.actual.what.recipient = i.c.original.creditor ∧
    i.a.actual.time.earlier i.r.time = true ∧ i.r.time.through i.a.cut = true ∧
    i.r.what = {b with units := i.r.what.units} := by
  obtain ⟨_,_,l,⟨_,m,t,_,_,eq⟩,_,_,_,_,_,r,_⟩ := e
  obtain ⟨_,k,n⟩ := (OriginalReceipt.grounded_iff ..).mpr m
  have size := n.symm.trans (OriginalReceipt.amounts k).2.2.2.2.1
  rw [size] at eq
  exact ⟨eq,t,(OriginalReceipt.payment k).2.1,(OriginalReceipt.payment k).2.2.1,
    l.2.1,l.2.2.1,r.symm⟩

def lostAtPayment (i : Input) (d : Defect) : Bool :=
  decide (d ∈ (Arrangement.report i.w i.v (atPayment (before i.c i.h))).lostIssues)

theorem lost_iff {i g b} (e : Valid i g b) (d) :
    lostAtPayment i d = true ↔ Forfeit i.c i.h i.w i.v d := by
  obtain ⟨y,m,_⟩ := (AfterPayment.title_iff e.1 i.a i.w i.v b).mpr e.2.2.2.1
  have l := (Portion.lists m d).1
  have eq := (Portion.review_iff ..).mp m
  rw [eq.2.2.2.2.2,held_iff] at l
  rw [lostAtPayment,decide_eq_true_eq]
  exact l

def status (i : Input) (g : Point) : Outcome :=
  resolve i.h g.d i.r.time i.k (lostAtPayment i g.d)

theorem status_iff {i g b} (e : Valid i g b) (j : Point) (z) :
    status i j = z ↔ Meaning i.c i.h i.w i.v i.r j.d i.k z :=
  resolve_iff (lost_iff e j.d) z


def width (g : Point) (start qty : Nat) :=
  match g.part with
  | none => qty
  | some s => min s.hi (start + qty) - max s.lo start

def Covers (g : Point) (j : Nat) :=
  ∀ s, g.part = some s → s.lo ≤ j ∧ j < s.hi

theorem width_iff (g start qty) :
    0 < width g start qty ↔ ∃ j, start ≤ j ∧ j < start + qty ∧ Covers g j := by
  cases m : g.part with
  | none =>
    simp only [width,m,Covers]
    exact ⟨fun h => ⟨start,by omega,by omega,by simp⟩,fun ⟨_,_,k,_⟩ => by omega⟩
  | some s =>
    simp [width,m,Covers]
    constructor
    · intro h; exact ⟨max start s.lo,by omega,by omega,by omega,by omega⟩
    · rintro ⟨j,h,k,u,v⟩; omega

theorem width_le (g start qty) : width g start qty ≤ qty := by
  cases m : g.part <;> simp [width,m] <;> omega

def amount (g : Point) (u : Over.Answer) := width g u.cash.credited u.demand.credited

def answer (i : Input) (g : Point) (b : Bond) (es : Cash) : Over.Answer :=
  let a := balance b i.r.time es
  let q := settle a.openAmount i.r.what.units
  ⟨b,a,q,if 0 < width g a.credited q.credited then some (status i g) else none⟩

def read (i : Input) (g : Point) : List (Cash × Over.Answer) :=
  match inspect i g with
  | none => []
  | some b => (Parallel.atClaim i.r.time (seen i.p i.r)).map fun es => (es,answer i g b es)

theorem entry (i g es u) : (es,u) ∈ read i g ↔
    ∃ b, Valid i g b ∧ Parallel.CutAt i.r.time (seen i.p i.r) es ∧ answer i g b es = u := by
  unfold read
  cases m : inspect i g with
  | none => simp [← inspect_iff,m]
  | some b =>
    simp only [List.mem_map,Prod.mk.injEq,← inspect_iff,m,Option.some.injEq,
      Parallel.earlier_iff,exists_eq_left,exists_eq_left']
    exact ⟨fun ⟨_,h,rfl,u⟩ => ⟨h,u⟩,fun ⟨h,u⟩ => ⟨_,h,rfl,u⟩⟩


def Answered (i : Input) (g : Point) (es : Cash) (u : Over.Answer) :=
  Valid i g u.title ∧ Parallel.CutAt i.r.time (seen i.p i.r) es ∧
  (∃ n, Received u.title i.r.time es n ∧ Balances u.title.units n u.cash) ∧
  Balances u.cash.openAmount i.r.what.units u.demand ∧
  ∃ z, Meaning i.c i.h i.w i.v i.r g.d i.k z ∧
    (if 0 < amount g u then some z else none) = u.plea

theorem answer_iff (i g es u) : (es,u) ∈ read i g ↔ Answered i g es u := by
  rw [entry]
  constructor
  · rintro ⟨b,ok,t,rfl⟩
    exact ⟨ok,t,(Dogma.balance_iff ..).mp rfl,(Dogma.settle_iff ..).mp rfl,
      _,(status_iff ok g _).mp rfl,rfl⟩
  rintro ⟨f,t,c,q,z,l,r⟩
  refine ⟨u.title,f,t,?_⟩
  simp only [answer,(Dogma.balance_iff ..).mpr c,(Dogma.settle_iff ..).mpr q,
    (status_iff f g z).mpr l]
  unfold amount at r
  cases u
  rw [r]

theorem empty_iff (i g) : read i g = [] ↔ ¬ ∃ b, Valid i g b := by
  constructor
  · rintro h ⟨b,f⟩
    have m := (entry i g (seen i.p i.r) _).mpr ⟨b,f,Parallel.allPaid ..,rfl⟩
    rw [h] at m
    contradiction
  · intro h
    unfold read
    cases m : inspect i g with
    | none => rfl
    | some b => exact (h ⟨b,(inspect_iff ..).mp m⟩).elim

end Dogma.Personal.Alert.AfterPayment.PartialShield
