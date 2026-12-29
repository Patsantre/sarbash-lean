import Dogma.TierPriceClaims

set_option autoImplicit false




namespace Dogma.Exchange.Batch.StagePrices
open TierPrice (Table total)

def kind : Object → Object → Bool
  | .work _, .money _ | .thing _, .money _ => true
  | _, _ => false


def valid (a : Table) :=
  a.base.conversion == .unknown && kind a.order.lot.object a.order.cash.object &&
  a.prices.length == a.qty && total a.prices == a.face &&
  a.prices.all (fun p => decide (0 < p))

def Tariff (a : Table) :=
  a.base.conversion = .unknown ∧
  (∃ i j, (a.order.lot.object = .work i ∨ a.order.lot.object = .thing i) ∧
    a.order.cash.object = .money j) ∧
  a.prices.length = a.qty ∧ total a.prices = a.face ∧ ∀ p ∈ a.prices, 0 < p

theorem valid_iff (a : Table) : valid a = true ↔ Tariff a := by
  have k (x y) : kind x y = true ↔
      ∃ i j, (x = .work i ∨ x = .thing i) ∧ y = .money j := by
    cases x <;> cases y <;> simp [kind]
  simp [valid,Tariff,k,List.all_eq_true,and_assoc]



def group (ids : List Nat) : Nat → List Nat → List Nat × List Nat
  | _, [] => ([],[])
  | i, p::ps =>
    let z := group ids (i+1) ps
    if i ∈ ids then (p::z.1,z.2) else (z.1,p::z.2)

inductive ByNumber (ids : List Nat) : Nat → List Nat → List Nat → List Nat → Prop
  | nil (i) : ByNumber ids i [] [] []
  | kept {i p ps l r} : i ∈ ids → ByNumber ids (i+1) ps l r →
      ByNumber ids i (p::ps) (p::l) r
  | left {i p ps l r} : i ∉ ids → ByNumber ids (i+1) ps l r →
      ByNumber ids i (p::ps) l (p::r)

theorem group_iff (ids i ps l r) :
    group ids i ps = (l,r) ↔ ByNumber ids i ps l r := by
  constructor
  · induction ps generalizing i l r with
    | nil => simp [group]; rintro rfl rfl; exact .nil _
    | cons p ps ih =>
      obtain ⟨u,v,h⟩ : ∃ u v, group ids (i+1) ps = (u,v) :=
        ⟨_,_,rfl⟩
      by_cases k : i ∈ ids
      · simp [group,h,k]; rintro rfl rfl; exact .kept k (ih _ _ _ h)
      · simp [group,h,k]; rintro rfl rfl; exact .left k (ih _ _ _ h)
  · intro h
    induction h with
    | nil => rfl
    | kept k _ ih => simp [group,k,ih]
    | left k _ ih => simp [group,k,ih]

theorem ByNumber.partition {ids i ps l r} (h : ByNumber ids i ps l r) :
    l.length + r.length = ps.length ∧ total l + total r = total ps ∧
    ∀ p, p ∈ l ∨ p ∈ r → p ∈ ps := by
  induction h with
  | nil => simp [total]
  | kept _ _ ih =>
    simp only [List.length_cons,total,List.mem_cons]
    refine ⟨by omega,by omega,?_⟩
    rintro p ((e|m)|m)
    · exact .inl e
    · exact .inr (ih.2.2 p (.inl m))
    · exact .inr (ih.2.2 p (.inr m))
  | left _ _ ih =>
    simp only [List.length_cons,total,List.mem_cons]
    refine ⟨by omega,by omega,?_⟩
    rintro p (m|e|m)
    · exact .inr (ih.2.2 p (.inl m))
    · exact .inl e
    · exact .inr (ih.2.2 p (.inr m))

structure Piece where
  delivery : Delivery
  ids : List Nat
  deriving Repr, DecidableEq

inductive Act where
  | handed (piece : Piece)
  | accepted (piece : Piece)
  | returned (receipt : Key)
  deriving Repr, DecidableEq

abbrev Tape := List (Item Act)
abbrev Ledger := List (Item Piece)

def visible (xs : Tape) (t : Moment) := xs.filter (fun x => x.time.through t)
def put (x : Item Act) (p : Piece) : Item Piece := ⟨x.uid,x.deal,x.time,p⟩
def entry (e : Item Piece) : Item Delivery := ⟨e.uid,e.deal,e.time,e.what.delivery⟩
def entries (s : Ledger) := s.map entry
def numbers (s : Ledger) := s.bind (fun x => x.what.ids)



def eraseReceipt (s : Ledger) (k : Key) := s.filter (fun e => e.uid != k)

def next (s : Ledger) (x : Item Act) : Ledger :=
  match x.what with
  | .handed _ => s
  | .accepted p => put x p :: s
  | .returned k => eraseReceipt s k

def cashPolicy (a : Table) (ps : List Instalments.Piece) : Instalments.Policy :=
  ⟨a.order.divisiblePrice,false,false,ps,.citation,.ordinary⟩



def permissible (a : Table) (ps : List Instalments.Piece) (s : Ledger)
    (e : Item Delivery) :=
  let b := unpaid a.order.cash (entries s) e
  let pol := cashPolicy a ps
  Instalments.mustTake pol b e ||
    (decide (e.uid ∈ a.order.voluntaryPieces) && Instalments.inside (pol.forDebt b) e)

def CashOK (a : Table) (ps : List Instalments.Piece) (s : Ledger)
    (e : Item Delivery) :=
  let b := unpaid a.order.cash (entries s) e
  let pol := cashPolicy a ps
  Instalments.Due pol b e ∨
    e.uid ∈ a.order.voluntaryPieces ∧ Instalments.Divisible (pol.forDebt b) e

theorem permissible_iff (a ps s e) : permissible a ps s e = true ↔ CashOK a ps s e := by
  simp [permissible,CashOK,Instalments.must_iff,Instalments.inside_iff]

def fits (a : Table) (s : Ledger) (p : Item Piece) :=
  let e := entry p
  let ids := p.what.ids
  (a.order.lot.direct e && decide (ids.length = e.what.units) &&
    EventKeys.distinct ids &&
    ids.all (fun i => decide (0 < i ∧ i ≤ a.qty ∧ i ∉ numbers s)) &&
    (divisible a.order || e.what.units == a.qty)) ||
  (a.order.cash.direct e && decide (ids = []) &&
    decide (e.what.units ≤ (unpaid a.order.cash (entries s) e).units) &&
    (divisible a.order || e.what.units == a.face))

def Identified (a : Table) (s : Ledger) (p : Item Piece) :=
  let e := entry p
  let ids := p.what.ids
  (Qualifies a.order.lot e ∧ ids.length = e.what.units ∧ EventKeys.Unique ids ∧
    (∀ i ∈ ids, 0 < i ∧ i ≤ a.qty ∧ i ∉ numbers s) ∧
    (divisible a.order = true ∨ e.what.units = a.qty)) ∨
  (Qualifies a.order.cash e ∧ ids = [] ∧
    e.what.units ≤ (unpaid a.order.cash (entries s) e).units ∧
    (divisible a.order = true ∨ e.what.units = a.face))

theorem fits_iff (a s p) : fits a s p = true ↔ Identified a s p := by
  simp [fits,Identified,direct_iff,EventKeys.distinct_iff,List.all_eq_true,and_assoc]

def checkStep (a : Table) (ps : List Instalments.Piece) (s : Ledger) (x : Item Act) :=
  match x.what with
  | .handed p => fits a s (put x p)
  | .accepted p =>
    let e := entry (put x p)
    fits a s (put x p) && atEntry a.order (entries s) e &&
      (!a.order.cash.direct e || permissible a ps s e)
  | .returned k => s.any (fun e => e.uid == k && e.deal == x.deal)

def Step (a : Table) (ps : List Instalments.Piece) (s : Ledger) (x : Item Act) :=
  match x.what with
  | .handed p => Identified a s (put x p)
  | .accepted p =>
    let e := entry (put x p)
    Identified a s (put x p) ∧ ValidEntry a.order (entries s) e ∧
      (Qualifies a.order.cash e → CashOK a ps s e)
  | .returned k => ∃ e ∈ s, e.uid = k ∧ e.deal = x.deal

theorem step_iff (a ps s x) : checkStep a ps s x = true ↔ Step a ps s x := by
  cases h : x.what with
  | handed p => simp [checkStep,Step,h,fits_iff]
  | returned k => simp [checkStep,Step,h,List.any_eq_true]
  | accepted p =>
    cases q : a.order.cash.direct (entry (put x p)) <;>
      simp [checkStep,Step,h,fits_iff,entry_iff,← direct_iff,q,permissible_iff,and_assoc]

def run (a : Table) (ps : List Instalments.Piece) : Ledger → Tape → Option Ledger
  | s, [] => some s
  | s, x::xs => if checkStep a ps s x then run a ps (next s x) xs else none

inductive Steps (a : Table) (ps : List Instalments.Piece) : Ledger → Tape → Ledger → Prop
  | nil (s) : Steps a ps s [] s
  | cons {s x xs u} : Step a ps s x → Steps a ps (next s x) xs u → Steps a ps s (x::xs) u

theorem run_iff (a ps s xs u) : run a ps s xs = some u ↔ Steps a ps s xs u := by
  constructor
  · induction xs generalizing s with
    | nil => simp [run]; rintro rfl; exact .nil _
    | cons x xs ih =>
      rw [run]
      split
      next ok => exact fun h => .cons ((step_iff ..).mp ok) (ih _ h)
      next => simp
  · intro h
    induction h with
    | nil => rfl
    | cons ok _ ih => rw [run,if_pos ((step_iff ..).mpr ok),ih]



def gross (xs : Tape) : Entries := xs.filterMap fun x =>
  match x.what with
  | .accepted p => some (entry (put x p))
  | _ => none

inductive History where
  | ordered (receipts : Entries)
  | named (cashTerms : List Instalments.Piece) (xs : Tape)
  deriving Repr, DecidableEq

structure Sheet where
  z : Totals
  kept : List Nat
  rest : List Nat
  deriving Repr, DecidableEq

def Sheet.table (s : Sheet) (a : Table) : Table := {a with prices := s.kept ++ s.rest}

def sequential (a : Table) (z : Totals) : Sheet :=
  ⟨z,a.prices.take z.taken,a.prices.drop z.taken⟩

theorem back (a z) : (sequential a z).table a = a := by
  simp [sequential,Sheet.table,List.take_append_drop]

def wholeCheck (a : Table) (xs : Entries) (t : Moment) :=
  divisible a.order || (seen xs t).all fun e =>
    e.what.units == (if a.order.cash.direct e then a.face else a.qty)

def WholeCheck (a : Table) (xs : Entries) (t : Moment) :=
  divisible a.order = true ∨ ∀ e ∈ seen xs t,
    e.what.units = (if a.order.cash.direct e then a.face else a.qty)

theorem whole_iff (a xs t) : wholeCheck a xs t = true ↔ WholeCheck a xs t := by
  simp [wholeCheck,WholeCheck,List.all_eq_true]

def finish (a : Table) (t : Moment) (s : Ledger) : Option Sheet :=
  let z := Totals.mk (volume a.order.lot t (entries s)) (volume a.order.cash t (entries s))
  let g := group (numbers s) 1 a.prices
  if z.taken ≤ a.qty ∧ z.paid ≤ a.face ∧ g.1.length = z.taken
  then some ⟨z,g.1,g.2⟩ else none

def Counted (a : Table) (t : Moment) (s : Ledger) (y : Sheet) :=
  Received a.order.lot t (entries s) y.z.taken ∧ Received a.order.cash t (entries s) y.z.paid ∧
  y.z.taken ≤ a.qty ∧ y.z.paid ≤ a.face ∧ y.kept.length = y.z.taken ∧
  ByNumber (numbers s) 1 a.prices y.kept y.rest

theorem finish_iff (a t s y) : finish a t s = some y ↔ Counted a t s y := by
  obtain ⟨l,r,g⟩ : ∃ l r, group (numbers s) 1 a.prices = (l,r) := ⟨_,_,rfl⟩
  rcases y with ⟨⟨m,n⟩,u,v⟩
  simp only [finish,Counted,← received_iff,← group_iff,g,Prod.mk.injEq]
  split
  · next h =>
      simp only [Option.some.injEq,Sheet.mk.injEq,Totals.mk.injEq]
      constructor
      · rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩
        exact ⟨rfl,rfl,h.1,h.2.1,h.2.2,rfl,rfl⟩
      · rintro ⟨rfl,rfl,_,_,_,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · next h =>
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl,rfl,i,j,k,rfl,rfl⟩
      exact h ⟨i,j,k⟩

def read (a : Table) (b : History) (t : Moment) : Option Sheet :=
  if valid a then
    match b with
    | .ordered xs =>
      if wholeCheck a xs t then (Package.read a.book xs t).map (sequential a) else none
    | .named ps xs =>
      let vs := visible xs t
      if Package.quoted a.book && Trace.ordered vs && withinDay a.order (gross vs) t
      then (run a ps [] vs).bind (finish a t) else none
  else none

def Facts (a : Table) (b : History) (t : Moment) (y : Sheet) :=
  Tariff a ∧ match b with
  | .ordered xs =>
    WholeCheck a xs t ∧ ∃ z, Package.Journal a.book xs t z ∧ sequential a z = y
  | .named ps xs =>
    let vs := visible xs t
    Package.TermsOf a.book ∧ Trace.Admissible vs ∧ Daily a.order (gross vs) t ∧
      ∃ s, Steps a ps [] vs s ∧ Counted a t s y

theorem read_iff (a b t y) : read a b t = some y ↔ Facts a b t y := by
  cases b with
  | ordered xs =>
    cases v : valid a <;> cases w : wholeCheck a xs t <;> cases e : Package.read a.book xs t <;>
      simp [read,Facts,← valid_iff,← whole_iff,← Package.read_iff,v,w,e]
  | named ps xs =>
    have aux {α β : Type} (c : Bool) (o : Option α) (f : α → Option β) (u : β) :
        (if c then o.bind f else none) = some u ↔
          c = true ∧ ∃ s, o = some s ∧ f s = some u := by
      cases c <;> cases o <;> simp
    cases v : valid a <;>
      simp [read,Facts,← valid_iff,v,aux,Package.quote_iff,Trace.ordered_iff,calendar_iff,
        run_iff,finish_iff,and_assoc]

structure Sound (a : Table) (y : Sheet) : Prop where
  length : (y.kept ++ y.rest).length = a.qty
  price : total y.kept + total y.rest = a.face
  positive : ∀ p ∈ y.kept ++ y.rest, 0 < p
  count : y.kept.length = y.z.taken
  paid : y.z.paid ≤ a.face
  qtyPos : 0 < a.qty
  pricePos : 0 < a.face

theorem member (l r : List Nat) (p : Nat) : p ∈ l ++ r → p ∈ l ∨ p ∈ r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.mem_cons]
    rintro (e|k)
    · exact .inl (.inl e)
    · exact (ih k).elim (fun u => .inl (.inr u)) Or.inr

theorem facts_sound {a b t y} (h : Facts a b t y) : Sound a y := by
  obtain ⟨⟨_,_,len,amt,pos⟩,f⟩ := h
  cases b with
  | ordered xs =>
    obtain ⟨_,z,j,rfl⟩ := f
    have count : z.taken ≤ a.qty := j.2.2.2.2.2.2.1
    have ok := Package.allocated j
    have split := (TierPrice.cut a.prices z.taken).2
    rw [(TierPrice.cut _ _).1] at split
    refine ⟨?_,split.trans amt,?_,?_,j.2.2.2.2.2.2.2,ok.1,ok.2.1⟩
    · simpa [sequential,List.take_append_drop] using len
    · simpa [sequential,List.take_append_drop] using pos
    · have e := congrArg List.length (List.take_append_drop z.taken a.prices)
      rw [List.length_append,List.length_drop,len] at e
      change (a.prices.take z.taken).length = z.taken
      omega
  | named ps xs =>
    obtain ⟨terms,_,_,s,_,_,_,_,paid,cnt,part⟩ := f
    obtain ⟨sizes,prices,mem⟩ := part.partition
    refine ⟨?_,prices.trans amt,?_,cnt,paid,terms.2.1.1,terms.2.1.2.1⟩
    · rw [List.length_append,sizes,len]
    · intro p k
      exact pos p (mem p (member _ _ _ k))



def Unreturned (e : Item Piece) (xs : Tape) :=
  ∀ x ∈ xs, x.what ≠ .returned e.uid

def Issued (x : Item Act) (e : Item Piece) :=
  ∃ p, x.what = .accepted p ∧ e = put x p

def Live (e : Item Piece) : Tape → Prop
  | [] => False
  | x::xs => (Issued x e ∧ Unreturned e xs) ∨ Live e xs

theorem next_iff (e : Item Piece) (x : Item Act) (s : Ledger) :
    e ∈ next s x ↔ (e ∈ s ∧ x.what ≠ .returned e.uid) ∨ Issued x e := by
  cases k : x.what <;> simp [next,k,Issued,eraseReceipt,List.mem_filter,ne_comm,or_comm]

theorem Steps.live_iff {a ps s xs u} (h : Steps a ps s xs u) (e : Item Piece) :
    e ∈ u ↔ (e ∈ s ∧ Unreturned e xs) ∨ Live e xs := by
  induction h with
  | nil => simp [Live,Unreturned]
  | cons _ _ ih =>
    rw [ih,next_iff,Live]
    simp only [Unreturned,List.forall_mem_cons,or_and_right,and_assoc,or_assoc]

theorem number_iff (s : Ledger) (i : Nat) :
    i ∈ numbers s ↔ ∃ e ∈ s, i ∈ e.what.ids := by
  have join (l r : List Nat) : i ∈ l ++ r ↔ i ∈ l ∨ i ∈ r := by
    refine ⟨member _ _ i,?_⟩
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.mem_cons,List.cons_append,or_assoc]
      exact fun m => m.elim Or.inl (fun k => .inr (ih k))
  induction s with
  | nil => simp [numbers]
  | cons p ps ih =>
    change i ∈ p.what.ids ++ numbers ps ↔ _
    rw [join]
    constructor
    · rintro (k|k)
      · exact ⟨p,by simp,k⟩
      · obtain ⟨e,m,q⟩ := ih.mp k
        exact ⟨e,List.mem_cons_of_mem p m,q⟩
    · rintro ⟨e,m,k⟩
      rcases List.mem_cons.mp m with e|m
      · subst e; exact .inl k
      · exact .inr (ih.mpr ⟨_,m,k⟩)

def Retained (xs : Tape) (t : Moment) (i : Nat) :=
  ∃ e, Live e (visible xs t) ∧ i ∈ e.what.ids

theorem priceByStage {a ps xs t y} (f : Facts a (.named ps xs) t y) :
    ∃ ids, (∀ i, i ∈ ids ↔ Retained xs t i) ∧ ByNumber ids 1 a.prices y.kept y.rest := by
  obtain ⟨_,_,_,_,s,h,_,_,_,_,_,byId⟩ := f
  refine ⟨numbers s,fun i => ?_,byId⟩
  simp [number_iff,h.live_iff,Retained]

end Dogma.Exchange.Batch.StagePrices
