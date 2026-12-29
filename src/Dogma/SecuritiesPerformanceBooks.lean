import Dogma.SecuritiesPerformance



set_option autoImplicit false
namespace Dogma.SecuritiesPerformance
open Cession (Right)
open SecurityInKind

def Lot.numbers (u : Lot) := u.record.uid :: ids u.act

def Case.numbers (f : Case) (us : List Lot) :=
  [f.original.b.key, f.grant.uid] ++ f.prior.map Item.uid ++ us.bind Lot.numbers

def initial (f : Case) (n : Nat) : Right :=
  {f.original with b:={f.original.b with units:=f.original.b.units-n}}

def ready (f : Case) (t : Moment) (us : List Lot) :=
  decide (us ≠ []) && Personal.Promise.Natural.proper f.file t f.prior &&
  f.prior.all (fun a => us.all fun u => a.time.earlier u.act.raw.delivery.time) &&
  Trace.ordered (us.map Lot.record) && Trace.ordered (chronicle (us.map Lot.act)) &&
  Many.distinct (f.numbers us)

def Ready (f : Case) (t : Moment) (us : List Lot) :=
  us ≠ [] ∧ Personal.Promise.Natural.History f.file t f.prior ∧
  (∀ a ∈ f.prior, ∀ u ∈ us, a.time.earlier u.act.raw.delivery.time = true) ∧
  Trace.Admissible (us.map Lot.record) ∧ Trace.Admissible (chronicle (us.map Lot.act)) ∧
  Many.Distinct (f.numbers us)

theorem ready_iff (f t us) : ready f t us = true ↔ Ready f t us := by
  simp only [ready, Ready, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true,
    Personal.Promise.Natural.history_iff, Trace.ordered_iff, Many.distinct_iff, and_assoc]



inductive Ledger (f : Case) (t : Moment) : Right → Nat → List Lot → Book → Prop
  | done {r used room} (free : used + room = f.cover.cap) :
      Ledger f t r used [] ⟨r,room,[]⟩
  | add {r used u z us b} (first : Due f t r used u z)
      (tail : Ledger f t z.share.prior (used+u.record.what.units) us b) :
      Ledger f t r used (u::us) (put z b)

def enter (f : Case) (t : Moment) (r : Right) (used : Nat) : List Lot → Option Book
  | [] => if used ≤ f.cover.cap then some ⟨r,f.cover.cap-used,[]⟩ else none
  | u::us => do
    let z ← step f t r used u
    let b ← enter f t z.share.prior (used+z.share.acquired.b.units) us
    return put z b

theorem enter_iff (f t r used us b) : enter f t r used us = some b ↔ Ledger f t r used us b := by
  constructor
  · induction us generalizing r used b with
    | nil =>
      rw [enter]
      split
      · intro h
        cases Option.some.inj h
        exact .done (by omega)
      · intro h; cases h
    | cons u us ih =>
      rw [enter]
      intro h
      obtain ⟨z,g,q⟩ := Option.bind_eq_some.mp h
      obtain ⟨b',rest,e⟩ := Option.bind_eq_some.mp q
      have ok := (step_iff ..).mp g
      rw [ok.recorded] at rest
      cases Option.some.inj e
      exact .add ok (ih _ _ _ rest)
  · intro h
    induction h with
    | done free =>
      rw [enter, if_pos (by omega)]
      congr 2
      omega
    | add first _ ih =>
      rw [enter, (step_iff ..).mpr first]
      simp only [bind, Option.bind, first.recorded, ih]
      rfl

def settleBook (f : Case) (t : Moment) (us : List Lot) :=
  let n := volume f.original.b t f.prior
  if ready f t us && decide (n ≤ f.original.b.units) then
    enter f t (initial f n) 0 us
  else none

def Settled (f : Case) (t : Moment) (us : List Lot) (b : Book) :=
  Ready f t us ∧ ∃ n, Received f.original.b t f.prior n ∧ n ≤ f.original.b.units ∧
    Ledger f t (initial f n) 0 us b

theorem settleBook_iff (f t us b) : settleBook f t us = some b ↔ Settled f t us b := by
  simp only [settleBook, Settled, ←Dogma.received_iff, exists_eq_left,
    ←ready_iff, ←enter_iff, Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp_all [and_assoc]
  intro a le; have lt := ‹ready f t us = true → _› a; omega

def units (us : List Lot) := amount (us.map Lot.act)

theorem totals {f t r used us b} (h : Ledger f t r used us b)
    (supply : used ≤ f.stock.available) :
    b.balance.b.units + units us = r.b.units ∧ used + units us + b.room = f.cover.cap ∧
    used + units us ≤ f.stock.available ∧ acquired b.awards = units us ∧
    b.awards.length = us.length ∧ b.balance = {r with b:={r.b with units:=b.balance.b.units}} := by
  induction h with
  | done free =>
    simp [units, amount, acquired, free, supply]
  | @add r used u z us b a _ ih =>
    obtain ⟨_,qty,left,_,stock,_⟩ := extent a
    have same := a.recorded
    obtain ⟨x,y,w,v,l,eq⟩ := ih (by omega)
    rw [a.2.2.1.1] at eq
    change b.balance.b.units + (u.act.raw.attributed + units us) = _ ∧
      used + (u.act.raw.attributed + units us) + b.room = _ ∧
      used + (u.act.raw.attributed + units us) ≤ _ ∧
      z.share.acquired.b.units + acquired b.awards = u.act.raw.attributed + units us ∧
      b.awards.length + 1 = us.length + 1 ∧ _
    exact ⟨by omega,by omega,by omega,by omega,by omega,eq⟩

theorem conservation {f t us b} (h : settleBook f t us = some b) :
    ∃ n, Received f.original.b t f.prior n ∧
      n + acquired b.awards + b.balance.b.units = f.original.b.units ∧
      acquired b.awards + b.room = f.cover.cap ∧
      acquired b.awards ≤ f.stock.available ∧ acquired b.awards = units us ∧
      b.awards.length = us.length ∧
      b.balance = {f.original with b:={f.original.b with units:=b.balance.b.units}} := by
  obtain ⟨_,n,p,le,hist⟩ := (settleBook_iff ..).mp h
  obtain ⟨a,c,d,e,g,k⟩ := totals hist (Nat.zero_le _)
  change b.balance.b.units + units us = f.original.b.units - n at a
  exact ⟨n,p,by omega,by omega,by omega,e,g,k⟩


def registered : List Lot → Nat
  | [] => 0
  | u::us => u.record.what.units + registered us

theorem Ledger.agrees {f t r used us b} (h : Ledger f t r used us b) :
    acquired b.awards = registered us := by
  induction h with
  | done => rfl
  | add a _ ih => simp only [put, acquired, registered, a.recorded, ih]

theorem balances {f t us b} (h : settleBook f t us = some b) :
    registered us = acquired b.awards ∧
    volume f.original.b t f.prior + registered us + b.balance.b.units = f.original.b.units ∧
    registered us + b.room = f.cover.cap ∧
    registered us + (f.stock.available - registered us) = f.stock.available := by
  obtain ⟨_,_,_,_,ledger⟩ := (settleBook_iff ..).mp h
  obtain ⟨n,p,a,c,d,_⟩ := conservation h
  have vol := (Dogma.received_iff ..).mpr p
  rw [←ledger.agrees]
  exact ⟨rfl,by omega,c,by omega⟩

theorem noExcess (f t us) (bad : f.original.b.units < volume f.original.b t f.prior + units us ∨
    f.cover.cap < units us ∨ f.stock.available < units us) :
    settleBook f t us = none := by
  cases h : settleBook f t us with
  | none => rfl
  | some b =>
    obtain ⟨n,p,a,c,d,e,_⟩ := conservation h
    have vol := (Dogma.received_iff ..).mpr p
    omega

theorem distinctTail {pre xs : List Key} (h : Many.Distinct (pre ++ xs)) :
    Many.Distinct xs := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => cases h with | cons _ tail => exact ih tail

theorem separate {xs ys : List Key} (h : Many.Distinct (xs ++ ys)) :
    ∀ k ∈ xs, k ∉ ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h with
    | cons fresh rest =>
      intro k mem
      rcases List.mem_cons.mp mem with rfl | p
      · exact fun q => fresh (Joint.append.mpr (.inr q))
      · exact ih rest k p



theorem noReplay (f t) (pre : List Lot) (u : Lot) (tail : List Lot) (k : Key)
    (a : k ∈ u.numbers) (b : k ∈ tail.bind Lot.numbers) :
    settleBook f t (pre ++ u::tail) = none := by
  cases h : settleBook f t (pre ++ u::tail) with
  | none => rfl
  | some book =>
    have ok := ((settleBook_iff ..).mp h).1.2.2.2.2.2
    rw [Case.numbers, List.append_bind] at ok
    exact False.elim (separate (distinctTail (distinctTail ok)) k a b)

theorem noPriorReplay (f t us k) (old : k ∈ f.prior.map Item.uid)
    (again : k ∈ us.bind Lot.numbers) : settleBook f t us = none := by
  cases h : settleBook f t us with
  | none => rfl
  | some book =>
    have ok := ((settleBook_iff ..).mp h).1.2.2.2.2.2
    exact False.elim (separate ok k (Joint.append.mpr (.inr old)) again)



inductive Request where
  | standard (v : Reading) (c : Cover) (r : Right) (xs : List Act)
  | securities (f : Case) (us : List Lot)

def Request.keys : Request → List Key
  | .standard _ c r xs => r.b.key :: c.deed.key :: xs.bind ids
  | .securities f us => f.numbers us



def Request.funds : Request → List (Key × Key)
  | .standard .. => []
  | .securities f _ => [(f.stock.debit.account,f.stock.issue)]

def Request.read (t : Moment) : Request → Option Book
  | .standard v c r xs => series v c r t xs
  | .securities f us => settleBook f t us

def Recorded (t : Moment) (b : Book) : Request → Prop
  | .standard v c r xs => Trace.Admissible (chronicle xs) ∧
      Many.Distinct (xs.bind ids) ∧ Accounted v c t r 0 xs b
  | .securities f us => Settled f t us b

theorem read_iff (t q b) : Request.read t q = some b ↔ Recorded t b q := by
  cases q
  · exact series_iff ..
  · exact settleBook_iff ..

structure Input where
  cut : Moment
  books : List Request

  reserved : List Key := []

def apart (used : List Key) (q : Request) (qs : List Request) :=
  q.keys.all (fun k => decide (k ∉ used ++ qs.bind Request.keys)) &&
  q.funds.all (fun a => decide (a ∉ qs.bind Request.funds))

def Apart (used : List Key) (q : Request) (qs : List Request) :=
  (∀ k ∈ q.keys, k ∉ used ∧ k ∉ qs.bind Request.keys) ∧
  (∀ a ∈ q.funds, a ∉ qs.bind Request.funds)

theorem apart_iff (used q qs) : apart used q qs = true ↔ Apart used q qs := by
  simp only [apart, Apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Joint.append, not_or]

def readAll (t : Moment) (used : List Key) : List Request → Option (List Book)
  | [] => some []
  | q::qs =>
    if apart used q qs then do
      let b ← q.read t
      let bs ← readAll t used qs
      return b :: bs
    else none

inductive Answer (t : Moment) (used : List Key) : List Request → List Book → Prop
  | nil : Answer t used [] []
  | cons {q qs b bs} (fresh : Apart used q qs) (here : Recorded t b q)
      (rest : Answer t used qs bs) : Answer t used (q::qs) (b::bs)

def evaluate (i : Input) := readAll i.cut i.reserved i.books

theorem readAll_iff (t used qs bs) : readAll t used qs = some bs ↔ Answer t used qs bs := by
  constructor
  · induction qs generalizing bs with
    | nil =>
      intro h
      cases Option.some.inj h
      exact .nil
    | cons q qs ih =>
      rw [readAll]
      split
      · rename_i guard
        intro h
        obtain ⟨b,p,y⟩ := Option.bind_eq_some.mp h
        obtain ⟨rest,u,e⟩ := Option.bind_eq_some.mp y
        cases Option.some.inj e
        exact .cons ((apart_iff ..).mp guard) ((read_iff ..).mp p) (ih _ u)
      · intro h; cases h
  · intro h
    induction h with
    | nil => rfl
    | cons g p _ ih =>
      rw [readAll, if_pos ((apart_iff ..).mpr g), (read_iff ..).mpr p]
      simp only [bind, Option.bind, ih]
      rfl

theorem evaluate_iff (i bs) :
    evaluate i = some bs ↔ Answer i.cut i.reserved i.books bs :=
  readAll_iff ..

theorem refused_iff (i) : evaluate i = none ↔ ¬ ∃ bs, Answer i.cut i.reserved i.books bs := by
  simp only [←evaluate_iff]
  cases evaluate i <;> simp


theorem standard (t v c r xs) :
    evaluate ⟨t,[.standard v c r xs],[]⟩ = (series v c r t xs).map (fun b => [b]) := by
  let q := Request.standard v c r xs
  have free : apart [] q [] = true := (apart_iff ..).mpr (by simp [Apart])
  change readAll t [] [q] = _
  rw [readAll, if_pos free, readAll]
  change (series v c r t xs).bind _ = _
  cases series v c r t xs <;> rfl

theorem single (t f us) :
    evaluate ⟨t,[.securities f us],[]⟩ = (settleBook f t us).map (fun b => [b]) := by
  let q := Request.securities f us
  have free : apart [] q [] = true := (apart_iff ..).mpr (by simp [Apart])
  change readAll t [] [q] = _
  rw [readAll, if_pos free, readAll]
  change (settleBook f t us).bind _ = _
  cases settleBook f t us <;> rfl

theorem blocked (t used) (pre : List Request) (q : Request) (tail : List Request)
    (h : ¬ Apart used q tail) : evaluate ⟨t,pre ++ q::tail,used⟩ = none := by
  apply (refused_iff _).mpr
  change ¬∃ bs, Answer t used (pre ++ q::tail) bs
  rintro ⟨bs,ok⟩
  induction pre generalizing bs with
  | nil => cases ok with | cons g _ _ => exact h g
  | cons a pre ih => cases ok with | cons _ _ rest => exact ih _ rest

theorem acrossBooks (t used pre q tail k) (a : k ∈ q.keys)
    (b : k ∈ used ∨ k ∈ tail.bind Request.keys) :
    evaluate ⟨t,pre ++ q::tail,used⟩ = none := by
  apply blocked
  exact fun ok => b.elim (ok.1 k a).1 (ok.1 k a).2

theorem sameStock (t used pre q tail a) (one : a ∈ q.funds)
    (two : a ∈ tail.bind Request.funds) :
    evaluate ⟨t,pre ++ q::tail,used⟩ = none :=
  blocked _ _ _ _ _ (fun ok => ok.2 a one two)



theorem one_iff (t f u bs) :
    evaluate ⟨t,[.securities f [u]],[]⟩ = some bs ↔
    Ready f t [u] ∧ ∃ n, Received f.original.b t f.prior n ∧ n ≤ f.original.b.units ∧
      ∃ z, Due f t (initial f n) 0 u z ∧ bs = [⟨z.share.prior,z.free,[z]⟩] := by
  rw [single]
  constructor
  · intro h
    obtain ⟨b,ok,rfl⟩ := Option.map_eq_some.mp h
    obtain ⟨good,n,p,le,history⟩ := (settleBook_iff ..).mp ok
    cases history with
    | @add _ _ _ z _ _ a rest =>
      cases rest with
      | done free =>
        have qty := a.recorded
        have cap := (extent a).2.2.2.1
        have eq := (extent a).2.1
        refine ⟨good,n,p,le,z,a,?_⟩
        simp only [put, List.cons.injEq, Book.mk.injEq]
        exact ⟨⟨trivial,by omega,trivial⟩,trivial⟩
  · rintro ⟨good,n,p,le,z,a,rfl⟩
    apply Option.map_eq_some.mpr
    refine ⟨_,(settleBook_iff ..).mpr ⟨good,n,p,le,.add a (.done ?_)⟩,rfl⟩
    rw [←a.recorded,(extent a).2.1]
    exact (extent a).2.2.2.1



def firstChecks (t : Moment) (f : Case) (u : Lot) :=
  inspectLot f t (initial f (volume f.original.b t f.prior)) 0 u

theorem firstChecks_iff (t f u) :
    (evaluate ⟨t,[.securities f [u]],[]⟩).isSome = true ↔
      Ready f t [u] ∧ volume f.original.b t f.prior ≤ f.original.b.units ∧
      (firstChecks t f u).pass = true := by
  rw [Option.isSome_iff_exists,firstChecks,inspect_iff]
  constructor
  · rintro ⟨bs,h⟩
    obtain ⟨g,n,p,le,z,a,_⟩ := (one_iff ..).mp h
    rw [(Dogma.received_iff ..).mpr p]
    exact ⟨g,le,a.1⟩
  · rintro ⟨g,le,ok⟩
    let n := volume f.original.b t f.prior
    let z := award f.cover (initial f n) 0 u.act
    have a : Due f t (initial f n) 0 u z :=
      ⟨ok,(effect_iff _ _ _ _ _ ok.2.2.2.2.2.2.2.2.1).mp rfl⟩
    exact ⟨_,(one_iff ..).mpr ⟨g,n,(Dogma.received_iff ..).mp rfl,le,z,a,rfl⟩⟩

end Dogma.SecuritiesPerformance
