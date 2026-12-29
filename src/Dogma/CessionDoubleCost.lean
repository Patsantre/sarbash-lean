import Dogma.CessionBankStages
import Dogma.Distinct
set_option autoImplicit false
namespace Dogma.Cession.Bank.Price.Pair




structure Line where
  wire : Instruction
  credit : Posting
  tariff : Rate
  invoice : Charge
structure Row where
  paid : Item Delivery
  forWire : Option Key

def bucket (rs : List Row) (k : Key) :=
  (rs.filter (fun r => r.forWire==some k)).map Row.paid

theorem allocated (rs k x) :
    x ∈ bucket rs k ↔ ∃ r ∈ rs, r.forWire=some k ∧ r.paid=x := by
  simp [bucket,List.mem_map,List.mem_filter,and_assoc]

def unique (rs : List Row) := Many.distinct (rs.map (fun r => r.paid.uid))

theorem identifies (rs : List Row) (u : unique rs=true) (a b : Row)
    (m : a ∈ rs) (n : b ∈ rs) (h : a.paid.uid=b.paid.uid) : a=b := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    simp only [unique,List.map,Many.distinct,Bool.and_eq_true,decide_eq_true_eq] at u
    rcases List.mem_cons.mp m with rfl|s
    · rcases List.mem_cons.mp n with e|t
      · exact e.symm
      · exact False.elim (u.1 (List.mem_map.mpr ⟨_,t,h.symm⟩))
    · rcases List.mem_cons.mp n with rfl|t
      · exact False.elim (u.1 (List.mem_map.mpr ⟨_,s,h⟩))
      · exact ih u.2 s t

theorem exclusive (rs i j a b) (u : unique rs=true)
    (x : a ∈ bucket rs i) (y : b ∈ bucket rs j) (eq : a.uid=b.uid) : i=j ∧ a=b := by
  obtain ⟨r,m,p,rfl⟩ := (allocated ..).mp x
  obtain ⟨s,n,q,rfl⟩ := (allocated ..).mp y
  have w := identifies _ u r s m n eq
  subst s
  exact ⟨Option.some.inj (p.symm.trans q),rfl⟩

def keys (u : Case) (l r : Line) :=
  [u.placement.m.id,l.wire.id,r.wire.id,l.credit.id,r.credit.id]

def dates (l r : Line) (xs : List Row) :=
  Trace.ordered (xs.map Row.paid) &&
    xs.all (fun x => x.paid.time != l.credit.booked && x.paid.time != r.credit.booked &&
      x.paid.time != l.wire.ordered && x.paid.time != r.wire.ordered) &&
    l.wire.ordered.earlier l.credit.booked && l.credit.booked.earlier r.wire.ordered &&
    r.wire.ordered.earlier r.credit.booked

theorem dates_iff (l r xs) : dates l r xs=true ↔ Trace.Admissible (xs.map Row.paid) ∧
    (∀ x ∈ xs, x.paid.time≠l.credit.booked ∧ x.paid.time≠r.credit.booked ∧
      x.paid.time≠l.wire.ordered ∧ x.paid.time≠r.wire.ordered) ∧
    l.wire.ordered.earlier l.credit.booked=true ∧ l.credit.booked.earlier r.wire.ordered=true ∧
    r.wire.ordered.earlier r.credit.booked=true := by
  simp [dates,Trace.ordered_iff,List.all_eq_true,and_assoc]

def inside (u : Case) (l r : Line) (xs : List Row) (t : Moment) :=
  Many.distinct (keys u l r) && unique xs && dates l r xs &&
    l.credit.booked.earlier r.credit.booked &&
    decide (l.wire.amount+r.wire.amount≤u.placement.bargain.quantity) &&
    xs.all (fun x => x.paid.time.through t && decide (x.paid.uid ∉ keys u l r) &&
      (x.forWire==some l.wire.id || x.forWire==some r.wire.id))

def Family (u : Case) (l r : Line) (xs : List Row) (t : Moment) :=
  Many.Distinct (keys u l r) ∧ Many.Distinct (xs.map (fun x => x.paid.uid)) ∧
    dates l r xs=true ∧ l.credit.booked.earlier r.credit.booked=true ∧
    l.wire.amount+r.wire.amount≤u.placement.bargain.quantity ∧
    ∀ x ∈ xs, x.paid.time.through t=true ∧ x.paid.uid ∉ keys u l r ∧
      (x.forWire=some l.wire.id ∨ x.forWire=some r.wire.id)

theorem inside_iff (u l r xs t) : inside u l r xs t=true ↔ Family u l r xs t := by
  simp [inside,Family,unique,List.all_eq_true,Many.distinct_iff,and_assoc]

def figure (u : Case) (l : Line) (v : Cost.Reading) (t : Moment) (b : Mail.Box) (rs : List Row) :=
  finish {u with order:=l.wire} v l.tariff l.credit l.invoice t (bucket rs l.wire.id) b

def two (u : Case) (l r : Line) (v : Cost.Reading) (t : Moment) (b : Mail.Box) (rs : List Row) :=
  if inside u l r rs t then do
    let a ← figure u l v t b rs
    let z ← figure u r v t b rs
    some (a,z)
  else none

theorem pair_iff (u l r v t b rs a z) : two u l r v t b rs=some (a,z) ↔
    Family u l r rs t ∧ figure u l v t b rs=some a ∧ figure u r v t b rs=some z := by
  rw [←inside_iff]
  cases k : inside u l r rs t <;> cases p : figure u l v t b rs <;>
    cases q : figure u r v t b rs <;> simp [two,k,p,q]

theorem ordered {u l r v t b rs az} (h : two u l r v t b rs=some az) :
    Trace.Admissible (rs.map Row.paid) := by
  cases az
  exact ((dates_iff ..).mp ((pair_iff ..).mp h).1.2.2.1).1

theorem once {u l r v t b rs az} (h : two u l r v t b rs=some az)
    {x y} (p : x ∈ bucket rs l.wire.id) (q : y ∈ bucket rs r.wire.id) : x.uid≠y.uid := by
  cases az
  obtain ⟨⟨d,e,_⟩,_⟩ := (pair_iff ..).mp h
  intro same
  have w := (exclusive rs _ _ x y ((Many.distinct_iff ..).mpr e) p q same).1
  cases d with
  | cons _ tail =>
    cases tail with
    | cons notAgain _ => exact notAgain (List.mem_cons.mpr (Or.inl w))
end Dogma.Cession.Bank.Price.Pair
