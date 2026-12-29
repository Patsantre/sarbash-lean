import Dogma.StagePricesCourt

set_option autoImplicit false
namespace Dogma.Exchange.Batch.ServiceStage
open StagePrices (Tape Ledger Sheet visible numbers Retained)
open TierPrice (Table total)





structure Dates where
  supply : Moment
  money : Moment
  deriving Repr, DecidableEq

structure File where
  a : Table
  ps : List Instalments.Piece
  xs : Tape
  dates : Nat → Dates

structure Row where
  number : Nat
  price : Nat
  dates : Dates
  deriving Repr, DecidableEq

structure View where
  z : Totals
  kept : List Row
  rest : List Row
  deriving Repr, DecidableEq

def View.sheet (w : View) : Sheet := ⟨w.z,w.kept.map Row.price,w.rest.map Row.price⟩

def kinds : Object → Object → Bool
  | .service _, .money _ => true
  | x, y => StagePrices.kind x y

def valid (a : Table) :=
  a.base.conversion == .unknown && kinds a.order.lot.object a.order.cash.object &&
  a.prices.length == a.qty && total a.prices == a.face &&
  a.prices.all (fun p => decide (0 < p))

def Tariff (a : Table) :=
  a.base.conversion = .unknown ∧
  (∃ i j, (a.order.lot.object = .service i ∨ a.order.lot.object = .work i ∨
    a.order.lot.object = .thing i) ∧ a.order.cash.object = .money j) ∧
  a.prices.length = a.qty ∧ total a.prices = a.face ∧ ∀ p ∈ a.prices, 0 < p

theorem valid_iff (a) : valid a = true ↔ Tariff a := by
  have k (x y) : kinds x y = true ↔
      ∃ i j, (x = .service i ∨ x = .work i ∨ x = .thing i) ∧ y = .money j := by
    cases x <;> cases y <;> simp [kinds,StagePrices.kind]
  simp [valid,Tariff,k,List.all_eq_true,and_assoc]


def arrange (d : Nat → Dates) (ids : List Nat) : Nat → List Nat → List Row × List Row
  | _, [] => ([],[])
  | i, p :: ps =>
    let r : Row := ⟨i,p,d i⟩
    let w := arrange d ids (i+1) ps
    if i ∈ ids then (r::w.1,w.2) else (w.1,r::w.2)

inductive Assigned (d : Nat → Dates) (held : Nat → Prop) :
    Nat → List Nat → List Row → List Row → Prop
  | nil (i) : Assigned d held i [] [] []
  | received {i p ps l r} : held i → Assigned d held (i+1) ps l r →
      Assigned d held i (p::ps) (⟨i,p,d i⟩::l) r
  | missing {i p ps l r} : ¬held i → Assigned d held (i+1) ps l r →
      Assigned d held i (p::ps) l (⟨i,p,d i⟩::r)

theorem arranged_iff {ids : List Nat} {held : Nat → Prop} (mem : ∀ i, i ∈ ids ↔ held i)
    (d i ps l r) : arrange d ids i ps = (l,r) ↔ Assigned d held i ps l r := by
  constructor
  · induction ps generalizing i l r with
    | nil => simp [arrange]; rintro rfl rfl; exact .nil _
    | cons p ps ih =>
      obtain ⟨u,v,e⟩ : ∃ u v, arrange d ids (i+1) ps = (u,v) := ⟨_,_,rfl⟩
      by_cases k : i ∈ ids
      · simp [arrange,k,e]; rintro rfl rfl; exact .received ((mem i).mp k) (ih _ _ _ e)
      · simp [arrange,k,e]; rintro rfl rfl; exact .missing (mt (mem i).mpr k) (ih _ _ _ e)
  · intro h
    induction h with
    | nil => rfl
    | received k _ ih => simp [arrange,mem,k,ih]
    | missing k _ ih => simp [arrange,mem,k,ih]

theorem forgetDates (d ids i ps) :
    let w := arrange d ids i ps
    StagePrices.group ids i ps = (w.1.map Row.price,w.2.map Row.price) := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    by_cases k : i ∈ ids <;> simp [arrange,StagePrices.group,k,ih (i+1)]

def record (f : File) (s : Ledger) (y : Sheet) : View :=
  let w := arrange f.dates (numbers s) 1 f.a.prices
  ⟨y.z,w.1,w.2⟩

def read (f : File) (t : Moment) : Option View :=
  let vs := visible f.xs t
  if valid f.a && Package.quoted f.a.book && Trace.ordered vs &&
      withinDay f.a.order (StagePrices.gross vs) t then
    (StagePrices.run f.a f.ps [] vs).bind fun s =>
      (StagePrices.finish f.a t s).map (record f s)
  else none



def Facts (f : File) (t : Moment) (w : View) :=
  let vs := visible f.xs t
  Tariff f.a ∧ Package.TermsOf f.a.book ∧ Trace.Admissible vs ∧
  Daily f.a.order (StagePrices.gross vs) t ∧
  (∃ s, StagePrices.Steps f.a f.ps [] vs s ∧ StagePrices.Counted f.a t s w.sheet) ∧
  Assigned f.dates (Retained f.xs t) 1 f.a.prices w.kept w.rest

variable {f : File} {t : Moment} {w : View} {s : Ledger} {y : Sheet}

theorem retained_iff (h : StagePrices.Steps f.a f.ps [] (visible f.xs t) s) (i) :
    i ∈ numbers s ↔ Retained f.xs t i := by
  simp [StagePrices.number_iff,h.live_iff,Retained]

theorem record_sheet (h : StagePrices.Counted f.a t s y) :
    (record f s y).sheet = y := by
  have eq := (StagePrices.group_iff ..).mpr h.2.2.2.2.2
  rw [forgetDates f.dates] at eq
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  simp only [View.sheet,record,l,r]

theorem read_iff (f t w) : read f t = some w ↔ Facts f t w := by
  simp only [read,Facts]
  split <;> rename_i guard <;> simp only [Bool.and_eq_true,valid_iff,Package.quote_iff,Trace.ordered_iff,
    calendar_iff] at guard
  ·
    obtain ⟨⟨⟨v,p⟩,o⟩,d⟩ := guard
    simp only [v,p,o,d,true_and]
    constructor
    · intro e
      cases h : StagePrices.run f.a f.ps [] (visible f.xs t) with
      | none => simp [h] at e
      | some s =>
        cases j : StagePrices.finish f.a t s with
        | none => simp [h,j] at e
        | some y =>
          simp [h,j] at e
          subst w
          have st := (StagePrices.run_iff ..).mp h
          have c := (StagePrices.finish_iff ..).mp j
          exact ⟨⟨s,st,by rwa [record_sheet c]⟩,(arranged_iff (retained_iff st) ..).mp rfl⟩
    · rintro ⟨⟨s,h,c⟩,k⟩
      rw [(StagePrices.run_iff ..).mpr h]
      have e := (arranged_iff (retained_iff h) ..).mpr k
      simp [record,(StagePrices.finish_iff ..).mpr c,e,View.sheet]
  ·
    refine iff_of_false (by simp) ?_
    rintro ⟨v,p,o,d,_⟩
    exact guard ⟨⟨⟨v,p⟩,o⟩,d⟩

theorem sound (h : Facts f t w) : StagePrices.Sound f.a w.sheet := by
  obtain ⟨⟨_,_,len,amt,pos⟩,terms,_,_,⟨s,_,_,_,_,paid,cnt,part⟩,_⟩ := h
  obtain ⟨sizes,prices,mem⟩ := part.partition
  refine ⟨?_,prices.trans amt,?_,cnt,paid,terms.2.1.1,terms.2.1.2.1⟩
  · rw [List.length_append,sizes,len]
  · intro p k
    exact pos p (mem p (StagePrices.member _ _ _ k))


theorem legacyRead (f t) (old : ∀ i, f.a.order.lot.object ≠ .service i) :
    (read f t).map View.sheet = StagePrices.read f.a (.named f.ps f.xs) t := by
  have k : kinds f.a.order.lot.object f.a.order.cash.object =
      StagePrices.kind f.a.order.lot.object f.a.order.cash.object := by
    cases h : f.a.order.lot.object <;> cases f.a.order.cash.object <;>
      first | rfl | exact False.elim (old _ h)
  have v : valid f.a = StagePrices.valid f.a := by rw [valid,k]; rfl
  simp only [read,v,StagePrices.read,Bool.and_assoc]
  cases StagePrices.valid f.a <;> simp
  split
  next =>
    cases StagePrices.run f.a f.ps [] (visible f.xs t) with
    | none => rfl
    | some s =>
      cases h : StagePrices.finish f.a t s with
      | none => simp [h]
      | some y => simp [h,record_sheet ((StagePrices.finish_iff ..).mp h)]
  next => rfl



theorem liveAfterReturn (xs : Tape) (e : Item StagePrices.Piece)
    (id deal k : Nat) (stamp : Moment) :
    StagePrices.Live e (xs ++ [⟨id,deal,stamp,.returned k⟩]) ↔
      StagePrices.Live e xs ∧ e.uid ≠ k := by
  induction xs with
  | nil => simp [StagePrices.Live,StagePrices.Issued]
  | cons x xs ih =>
    have u : StagePrices.Unreturned e (xs ++ [⟨id,deal,stamp,.returned k⟩]) ↔
        StagePrices.Unreturned e xs ∧ e.uid ≠ k := by
      clear ih
      induction xs with
      | nil => simp [StagePrices.Unreturned,ne_comm]
      | cons y ys step =>
        simp only [StagePrices.Unreturned,List.forall_mem_cons,List.cons_append,and_assoc] at *
        exact and_congr_right (fun _ => step)
    change StagePrices.Live e (x :: (xs ++ [⟨id,deal,stamp,.returned k⟩])) ↔ _
    rw [StagePrices.Live,u,ih,StagePrices.Live,or_and_right,and_assoc]

theorem Assigned.kept {d held i ps l r} (a : Assigned d held i ps l r)
    (x : Row) (m : x ∈ l) : held x.number ∧ x.dates = d x.number := by
  induction a with
  | nil => cases m
  | received h _ ih =>
    rcases List.mem_cons.mp m with e|u
    · subst x; exact ⟨h,rfl⟩
    · exact ih u
  | missing _ _ ih => exact ih m

end Dogma.Exchange.Batch.ServiceStage
