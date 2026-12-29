import Dogma.SameAsset




set_option autoImplicit false
namespace Dogma.Reserve.SameAsset
open Refunds (Case History)
open Obligations.SecurityPayment (Basis)

def exchange (a b c : Thing) := if c = a then b else if c = b then a else c

theorem exchange_iff (a b c) : exchange a b c = b ↔ c = a := by
  by_cases h : c = a
  · simp [exchange,h]
  · by_cases k : c = b
    · subst c; simp [exchange,h,Ne.symm h]
    · simp [exchange,h,k]

def edit {α : Type} (g : α → α) (e : Item α) := {e with what := g e.what}

theorem order_edit {α : Type} (g : α → α) (xs : List (Item α)) :
    Trace.ordered (xs.map (edit g)) = Trace.ordered xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map,Trace.ordered,ih]
    have same : (xs.map (edit g)).all (fun b => (edit g e).uid != b.uid &&
          (edit g e).time.earlier b.time) =
        xs.all (fun b => e.uid != b.uid && e.time.earlier b.time) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.all_eq_true,edit]
    rw [same]

theorem filter_edit {α : Type} (g : α → α) (xs : List (Item α)) (t : Moment) :
    (xs.map (edit g)).filter (fun e => e.time.through t) =
    (xs.filter (fun e => e.time.through t)).map (edit g) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases h : e.time.through t <;> simp [List.filter,show (edit g e).time = e.time from rfl,h,ih]

def basisFor : Thing → Basis
  | .money _ => .payment
  | _ => .delivery

def inUnits (f : File) (a : Thing) : File :=
  {f with pact := {f.pact with asset := a}, funding := {f.funding with asset := a},
          due := {f.due with asset := a, basis := basisFor a}}

def restate (x : Case) (a : Thing) : Case := {x with file := inUnits x.file a}

def receipt (src dst : Thing) (e : Refunds.Receipt) :=
  {e with asset := exchange src dst e.asset}

def returns (f : File) (a : Thing) (xs : History) :=
  xs.map (edit (receipt f.pact.asset a))

theorem delivery_kind {a : Thing} (ok : Transferable a) :
    admitted a = true ∧ basisFor a = .delivery := by
  cases ok with
  | shares _ k | bonds _ k | goods _ k | other _ k => subst a; exact ⟨rfl,rfl⟩

theorem given_units {f u} (h : InKind.Itemized f u) {a} (ok : admitted a = true) (t) :
    given (inUnits f a).pact (inUnits f a).funding t = given f.pact f.funding t := by
  obtain ⟨_,_,adm,_,_,_,asset,_⟩ := (given_iff ..).mp h.1
  simp [given,inUnits,adm,asset,ok]

theorem scope_units {f t} (h : InKind.Itemized f t) {a} (ok : Transferable a) :
    InKind.Itemized (inUnits f a) t :=
  ⟨(given_units h (delivery_kind ok).1 t).trans h.1,(delivery_kind ok).2,
    h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,rfl,ok⟩

theorem draw_units {f u} (h : InKind.Itemized f u) {a} (ok : admitted a = true) (r v t) :
    draw r v (inUnits f a) t = draw r v f t := by
  have p : eligible a (basisFor a) = true ∧ basisFor a ≠ .penalty := by
    cases a <;> first | exact ⟨rfl,by intro h; contradiction⟩ | contradiction
  have g := given_units h ok t
  obtain ⟨_,b,i,s,q,k,w⟩ := h
  have m := (delivery f.pact f.due b).mpr ⟨i,s,q,k,w⟩
  have l : matchClaim (inUnits f a).pact (inUnits f a).due = true := by
    simp [inUnits,matchClaim,p.1,i,s,q]
  simp only [draw,covered,g,l,m]
  simp [inUnits,occurs,enables,allows,b,p.2]
  rfl

theorem amount_units {x : Case} {u} (h : InKind.Itemized x.file u)
    (ordinary : x.redirect = .none) {a} (ok : admitted a = true) (t) :
    Refunds.amount (restate x a) t = Refunds.amount x t := by
  have later : laterPart (inUnits x.file a).due = laterPart x.file.due := by
    cases a <;> simp [laterPart,inUnits,basisFor,h.2.1]
  simp only [Refunds.amount,Refunds.seen,restate,dated,settle,given_units h ok,draw_units h ok,
    ordinary,applicable,allocate,other,close,later]
  simp [inUnits,related,occurs]

theorem counts_units (f a e) :
    Refunds.counts (inUnits f a).pact (edit (receipt f.pact.asset a) e) =
      Refunds.counts f.pact e := by
  apply Bool.eq_iff_iff.mpr
  simp [Refunds.counts,inUnits,edit,receipt,exchange_iff]

theorem received_units (x a xs t) :
    Refunds.received (restate x a) (returns x.file a xs) t = Refunds.received x xs t := by
  simp only [Refunds.received,Refunds.atTime,returns,filter_edit,restate]
  generalize List.filter _ xs = ys
  induction ys with
  | nil => rfl
  | cons e ys ih => simp only [List.map,Refunds.total,counts_units,ih]; rfl

theorem timely_units {x : Case} {u} (h : InKind.Itemized x.file u)
    (ordinary : x.redirect = .none) {a} (ok : admitted a = true) (xs t) :
    Refunds.Timely (restate x a) (returns x.file a xs) t ↔ Refunds.Timely x xs t := by
  have keep (s : Moment) := received_units x a xs s
  unfold returns at keep ⊢
  simp only [Refunds.Timely,List.mem_map]
  have eq (e : Item Refunds.Receipt) : (edit (receipt x.file.pact.asset a) e).time = e.time := rfl
  have count (e : Item Refunds.Receipt) :
      Refunds.counts (restate x a).file.pact (edit (receipt x.file.pact.asset a) e) =
      Refunds.counts x.file.pact e := counts_units ..
  constructor
  · intro p e mem
    simpa only [count,eq,keep,amount_units h ordinary ok] using p _ ⟨e,mem,rfl⟩
  · rintro p _ ⟨e,mem,rfl⟩
    simpa only [count,eq,keep,amount_units h ordinary ok] using p e mem



theorem common {x : Case} {u} (h : InKind.Itemized x.file u)
    (ordinary : x.redirect = .none) {a} (ok : admitted a = true) (xs t) :
    Refunds.decideOn (restate x a) (returns x.file a xs) t = Refunds.decideOn x xs t := by
  have trace : Trace.Admissible (Refunds.atTime (returns x.file a xs) t) ↔
      Trace.Admissible (Refunds.atTime xs t) := by
    rw [← Trace.ordered_iff,← Trace.ordered_iff]
    simp only [Refunds.atTime,returns,filter_edit,order_edit]
  have eq (z) : Refunds.decideOn (restate x a) (returns x.file a xs) t = some z ↔
      Refunds.decideOn x xs t = some z := by
    rw [Refunds.settles,Refunds.settles,amount_units h ordinary ok,trace,
      timely_units h ordinary ok,received_units]
    rfl
  cases p : Refunds.decideOn (restate x a) (returns x.file a xs) t with
  | some z => exact ((eq z).mp p).symm
  | none =>
    cases q : Refunds.decideOn x xs t with
    | none => rfl
    | some z => exact p.symm.trans ((eq z).mpr q)



theorem transfer {x : Case} {t} (h : InKind.Itemized x.file t)
    (ordinary : x.redirect = .none) {a} (ok : Transferable a) (c : Key) (xs) :
    InKind.returnFile (restate x a) (returns x.file a xs) t = InKind.returnFile x xs t ∧
    InKind.returnFile x xs t =
      Refunds.decideOn (restate x (.money c)) (returns x.file (.money c) xs) t := by
  have scope : InKind.covers (restate x a).file t = true :=
    (InKind.exact ..).mpr (scope_units h ok)
  simp only [InKind.returnFile,scope,(InKind.exact ..).mpr h,if_true]
  exact ⟨common h ordinary (delivery_kind ok).1 xs t,
    (common h ordinary (a := .money c) rfl xs t).symm⟩


theorem assess_transfer {x : Case} {t} (h : InKind.Itemized x.file t)
    (ordinary : x.redirect = .none) {a} (ok : Transferable a) (xs n) :
    assess (restate x a) (returns x.file a xs) t
      {n with asset := exchange x.file.pact.asset a n.asset} = assess x xs t n := by
  have g := ((given_iff ..).mp h.1).2.2.2.2.2.2.1
  unfold assess
  rw [(transfer h ordinary ok 0 xs).1]
  cases InKind.returnFile x xs t with
  | none => rfl
  | some z =>
    have swap : a = exchange x.file.pact.asset a n.asset ↔ x.file.pact.asset = n.asset := by
      rw [eq_comm,exchange_iff,eq_comm]
    simp [restate,inUnits,(Position.archived ..).1,g,swap]




theorem unique (x xs t n) {a b} (ha : Answer x xs t n a) (hb : Answer x xs t n b) :
    a = b :=
  Option.some.inj (((answer_iff ..).mpr ha).symm.trans ((answer_iff ..).mpr hb))

end Dogma.Reserve.SameAsset
