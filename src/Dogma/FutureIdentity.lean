import Dogma.FutureLive



set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Dogma.Cession.Prospect.Individual
open Named.General.Sums

inductive Boundary where
  | strict
  | inclusive
  deriving DecidableEq, Repr

inductive Method where
  | described
  | soleLive
  deriving DecidableEq, Repr

def allows (b : Boundary) (w : Clause) (x : Sale) :=
  if b = .inclusive ∧ w.scope = .existing then x.born.through w.terms.agreed
  else admitted w x

def timing (b : Boundary) (w : Clause) (x : Sale) :=
  match b, w.stage with
  | .inclusive, .agreement => x.born.through w.terms.agreed
  | .inclusive, .transfer => true
  | _, _ => compatible w x

def domain (b : Boundary) (w : Clause) (j : Book) :=
  (stock j.claims w.date).filter (allows b w)

def finalists (b : Boundary) (w : Clause) (j : Book) :=
  ((domain b w j).filter (candidate w j)).filter fun x => covers w.wording (showAs w j x)

def Eligible (b : Boundary) (w : Clause) (j : Book) (x : Sale) :=
  x ∈ j.claims ∧ x.born.through w.date = true ∧
  (w.scope = .future → w.terms.agreed.earlier x.born = true) ∧
  (w.scope = .existing → x.born.earlier w.terms.agreed = true ∨
    b = .inclusive ∧ x.born = w.terms.agreed) ∧
  (w.circle = .original ∨ volume x.right.b w.date j.cash < x.right.b.units) ∧
  Within w.wording (showAs w j x)

def Only (b : Boundary) (w : Clause) (j : Book) (x : Sale) :=
  Eligible b w j x ∧ ∀ y, Eligible b w j y → x = y

def stipulated (m : Method) (w : Clause) :=
  w.choice == Choice.one && match m with
  | .described => criteria w.wording
  | .soleLive => w.circle == Circle.live && !criteria w.wording

def Warrant (m : Method) (w : Clause) :=
  w.choice = .one ∧ match m with
  | .described => w.wording ≠ {seller := w.wording.seller}
  | .soleLive => w.circle = .live ∧ w.wording = {seller := w.wording.seller}

def identifies (b : Boundary) (m : Method) (w : Clause) (j : Book) (x : Sale) :=
  stipulated m w && decide (finalists b w (earlierCash w j) = [x]) &&
    decide (finalists b w j = [x])

theorem stipulated_iff (m w) : stipulated m w = true ↔ Warrant m w := by
  cases m <;> simp [stipulated,Warrant,← criteria_iff]

theorem eligible_iff (b w j x) : x ∈ finalists b w j ↔ Eligible b w j x := by
  have vol : 0 < (basis j x w.date).openAmount ↔
      volume x.right.b w.date j.cash < x.right.b.units := by
    rw [amountAt]
    simp [balance,settle]
    omega
  have scope : allows b w x = true ↔
      (w.scope = .future → w.terms.agreed.earlier x.born = true) ∧
      (w.scope = .existing → x.born.earlier w.terms.agreed = true ∨
        b = .inclusive ∧ x.born = w.terms.agreed) := by
    cases b <;> cases e : w.scope <;> simp [allows,e,admitted,Moment.through,or_comm]
  simp only [finalists,domain,Eligible,List.mem_filter,stock_iff,scope,candidate,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,vol,covers_iff,and_assoc]

theorem filterKeys {α β : Type} {xs : List α} {f : α → β}
    (h : Many.Distinct (xs.map f)) (p : α → Bool) :
    Many.Distinct ((xs.filter p).map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h with | cons absent tail =>
      cases e : p x <;> simp only [List.filter_cons,e,if_true,Bool.false_eq_true,if_false,List.map]
      · exact ih tail
      refine .cons (fun k => ?_) (ih tail)
      obtain ⟨y,m,eq⟩ := List.mem_map.mp k
      exact absent (List.mem_map.mpr ⟨y,(List.mem_filter.mp m).1,eq⟩)

theorem earlierIds (j : Book) (w : Clause) (t)
    (byDate : w.date.through t = true) (h : Many.Distinct ((stock j.claims t).map pair)) :
    Many.Distinct ((stock j.claims w.date).map pair) := by
  have nested : stock (stock j.claims t) w.date = stock j.claims w.date := by
    suffices ∀ xs, stock (stock xs t) w.date = stock xs w.date from this _
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have le : x.born.through w.date = true → x.born.through t = true := by
        simp only [Moment.through_iff] at byDate ⊢
        omega
      unfold stock at *
      cases l : x.born.through w.date
      · cases k : x.born.through t <;> simp [List.filter_cons,l,k,ih]
      simp [List.filter_cons,l,le l,ih]
  rw [← nested]
  exact filterKeys h _

theorem smaller (j : Book) (w : Clause) (b : Boundary) (t)
    (byDate : w.date.through t = true) (h : Many.Distinct ((stock j.claims t).map pair)) :
    Many.Distinct ((domain b w j).map pair) := filterKeys (earlierIds j w t byDate h) _

theorem singleton {α β : Type} {xs : List α} {f : α → β} {x : α}
    (h : Many.Distinct (xs.map f)) :
    xs = [x] ↔ x ∈ xs ∧ ∀ y ∈ xs, x = y := by
  constructor
  · rintro rfl
    simp
  rintro ⟨m,only⟩
  cases xs with
  | nil => cases m
  | cons a xs =>
    have eq := only a (by simp)
    cases xs with
    | nil => rw [eq]
    | cons y ys =>
      cases h with | cons miss _ =>
        have ey := only y (by simp)
        exact (miss (List.mem_map.mpr ⟨y,by simp,congrArg f (ey.symm.trans eq)⟩)).elim

theorem only_iff (b w j x) (h : Many.Distinct ((domain b w j).map pair)) :
    finalists b w j = [x] ↔ Only b w j x := by
  have k : Many.Distinct ((finalists b w j).map pair) := filterKeys (filterKeys h _) _
  simp only [singleton k,eligible_iff,Only]

theorem identifies_iff (b m w j x) (h : Many.Distinct ((domain b w j).map pair)) :
    identifies b m w j x = true ↔ Warrant m w ∧
      Only b w (earlierCash w j) x ∧ Only b w j x := by
  simp only [identifies,Bool.and_eq_true,stipulated_iff,decide_eq_true_eq,
    only_iff b w (earlierCash w j) x h,only_iff b w j x h,and_assoc]

theorem one_iff (d xs x t s) :
    Selected d xs x .one t s ↔ d ≠ {seller := d.seller} ∧ selected d xs = [x] := by
  constructor
  · intro h
    obtain ⟨i,c,u⟩ := oneName h
    refine ⟨h.1 rfl,(singleton h.2.1).mpr ⟨(series_iff ..).mpr ⟨i,c⟩,?_⟩⟩
    intro y m
    obtain ⟨a,b⟩ := (series_iff ..).mp m
    exact u y a b
  rintro ⟨k,e⟩
  obtain ⟨i,c⟩ := (series_iff d xs x).mp (by rw [e];simp)
  refine ⟨fun _ => k,by rw [e];exact .cons (by simp) .nil,i,c,.inr (.inl ⟨rfl,?_⟩)⟩
  intro y m v
  have a := (series_iff ..).mpr ⟨m,v⟩
  rw [e] at a
  simpa [eq_comm] using a

theorem strictDomain (w j) : domain .strict w j = pool w j := by
  have e : allows .strict w = admitted w := by funext x; simp [allows]
  rw [domain,e,pool]

theorem projection (w j) :
    selected w.wording (catalog w j) = (finalists .strict w j).map (showAs w j) := by
  rw [finalists,strictDomain]
  unfold selected catalog
  generalize (pool w j).filter (candidate w j) = xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases e : covers w.wording (showAs w j y) <;> simp [List.filter_cons,e,ih]

theorem strict_iff (w j x s) (one : w.choice = .one)
    (ids : Many.Distinct ((domain .strict w j).map pair)) (mem : x ∈ domain .strict w j) :
    FitsDescription w j x s ↔ w.wording ≠ {seller := w.wording.seller} ∧
      finalists .strict w j = [x] := by
  rw [FitsDescription,one,sphere,one_iff,projection]
  apply and_congr_right
  intro _
  constructor
  · intro h
    cases a : finalists .strict w j with
    | nil => rw [a] at h; cases h
    | cons y ys =>
      have inside : y ∈ finalists .strict w j := by rw [a];simp
      have my := (List.mem_filter.mp (List.mem_filter.mp inside).1).1
      rw [a,List.map] at h
      obtain ⟨e,v⟩ := List.cons.inj h
      have same : pair y = pair x := by simpa only [coordinates] using congrArg pair e
      cases ys with
      | nil => rw [byPair ids my mem same]
      | cons => cases v
  intro h
  rw [h]
  rfl



def OpenClaim (b : Boundary) (w : Clause) (j : Book) (x : Sale) :=
  x ∈ domain b w j ∧ x.right.b.creditor = w.terms.seller ∧
    x.right.b.creditor ≠ x.right.b.debtor ∧ volume x.right.b w.date j.cash < x.right.b.units

theorem live_iff (b w j x) (live : w.circle = .live)
    (plain : w.wording = {seller:=w.terms.seller}) :
    Eligible b w j x ↔ OpenClaim b w j x := by
  rw [← eligible_iff]
  have balanceOk : 0 < (basis j x w.date).openAmount ↔
      volume x.right.b w.date j.cash < x.right.b.units := by
    simp only [amountAt,balance,settle]
    omega
  simp only [finalists,List.mem_filter,candidate,live,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,covers_iff,plain,OpenClaim]
  cases e : w.meaning <;>
    simp [Within,showAs,Live.remaining,e,balanceOk,and_assoc] <;> intro
  all_goals
    constructor
    · rintro ⟨u,k,_,o⟩
      exact ⟨o.symm,k,u⟩
    rintro ⟨o,k,u⟩
    exact ⟨u,k,by omega,o.symm⟩

theorem sole_iff (b w j x) (one : w.choice = .one) (live : w.circle = .live)
    (plain : w.wording = {seller:=w.terms.seller})
    (ids : Many.Distinct ((domain b w j).map pair)) :
    identifies b .soleLive w j x = true ↔
    (OpenClaim b w (earlierCash w j) x ∧ ∀ y, OpenClaim b w (earlierCash w j) y → x = y) ∧
    (OpenClaim b w j x ∧ ∀ y, OpenClaim b w j y → x = y) := by
  rw [identifies_iff _ _ _ _ _ ids]
  have k : Warrant .soleLive w := ⟨one,live,by rw [plain]⟩
  simp only [k,true_and,Only,live_iff b w _ _ live plain]

theorem noDescription (b w j x) (plain : w.wording = {seller:=w.wording.seller}) :
    identifies b .described w j x = false := by
  simp [identifies,stipulated,(criteria_iff _).mpr plain]

private theorem beforeVolume (x : Sale) (t : Moment) (ps : Live.Payments)
    (noneAt : ∀ p ∈ ps, p.time = t → (p.deal,p.what.forKey) ≠ pair x) :
    volume x.right.b t (ps.filter fun p => p.time.earlier t) = volume x.right.b t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun y i => noneAt y (.tail p i))
    cases k : p.time.earlier t
    · have miss : ¬ (p.time.through t = true ∧ x.right.b.direct p = true) := by
        rintro ⟨time,paid⟩
        have eq : p.time = t := by simpa [Moment.through,k] using time
        obtain ⟨a,b,_⟩ := (direct_iff ..).mp paid
        exact noneAt p (.head _) eq (Prod.ext a b)
      simp [List.filter_cons,k,volume,miss,tail]
    simp [List.filter_cons,k,volume,tail]

private theorem changed (b w j x t) (le : w.date.through t = true)
    (h : ¬ (Eligible b w (earlierCash w j) x ↔ Eligible b w j x)) :
    ∃ p ∈ dated j.cash t, p.time = w.date ∧ (p.deal,p.what.forKey) = pair x := by
  by_cases e : ∃ p ∈ j.cash, p.time = w.date ∧ (p.deal,p.what.forKey) = pair x
  · obtain ⟨p,i,l,a⟩ := e
    exact ⟨p,List.mem_filter.mpr ⟨i,l.symm ▸ le⟩,l,a⟩
  have vol := beforeVolume x w.date j.cash (fun p i k q => e ⟨p,i,k,q⟩)
  apply False.elim
  apply h
  simp only [Eligible,showAs,amountAt,balance,earlierCash,vol]




theorem noSwap (b w j t x y) (le : w.date.through t = true)
    (posted : Posted w j t) (ids : Many.Distinct ((stock j.claims t).map pair))
    (before : Only b w (earlierCash w j) x) (after : Only b w j y) : x = y := by
  by_cases same : x = y
  · exact same
  obtain ⟨p,i,l,a⟩ := changed b w j x t le (fun e => same (after.2 _ (e.mp before.1)).symm)
  obtain ⟨q,k,r,v⟩ := changed b w j y t le (fun e => same (before.2 _ (e.mpr after.1)))
  have first (z) (m : z ∈ dated j.cash t) (u : z.time = w.date) :
      Trace.First (fun p => p.time == w.date) (dated j.cash t) z := by
    refine ⟨m,by simp [u],?_⟩
    intro d _ eq
    simp [u,(beq_iff_eq ..).mp eq,Moment.through]
  have eq := Many.initial_unique _ _ _ _ posted.1 (first p i l) (first q k r)
  subst q
  exact byPair (earlierIds j w t le ids) ((stock_iff ..).mpr ⟨before.1.1,before.1.2.1⟩)
    ((stock_iff ..).mpr ⟨after.1.1,after.1.2.1⟩) (a.symm.trans v)

private theorem past {α : Type} (f : α → Bool) (xs ys : List α)
    (h : ∀ y ∈ ys, f y ≠ true) : (xs ++ ys).filter f = xs.filter f := by
  induction xs with
  | nil => exact List.filter_eq_nil.mpr h
  | cons a xs ih => simp only [List.cons_append,List.filter_cons,ih]



theorem fixedChoice (b m w j x) (xs : List Sale) (ps : Live.Payments)
    (newRights : ∀ y ∈ xs, w.date.earlier y.born = true)
    (newCash : ∀ p ∈ ps, w.date.earlier p.time = true) :
    identifies b m w {j with claims:=j.claims ++ xs,cash:=j.cash ++ ps} x =
      identifies b m w j x := by
  have sc : stock (j.claims ++ xs) w.date = stock j.claims w.date := by
    apply past
    intro y i k
    have l := newRights y i
    rw [Moment.before_iff] at l
    rw [Moment.through_iff] at k
    omega
  have dc : dated (j.cash ++ ps) w.date = dated j.cash w.date := by
    apply past
    intro p i k
    have l := newCash p i
    rw [Moment.before_iff] at l
    rw [Moment.through_iff] at k
    omega
  have ec : (j.cash ++ ps).filter (fun p => p.time.earlier w.date) =
      j.cash.filter (fun p => p.time.earlier w.date) := by
    apply past
    intro p i k
    have l := newCash p i
    simp only [Moment.before_iff] at k l
    omega
  have equal (u v : Book) (s : stock u.claims w.date = stock v.claims w.date)
      (g : dated u.cash w.date = dated v.cash w.date) : finalists b w u = finalists b w v := by
    have k : candidate w u = candidate w v := by funext y; simp only [candidate,basis,wires,g]
    simp only [finalists,domain,s,k,showAs,basis,wires,g]
  unfold identifies
  let k := {j with claims:=j.claims ++ xs,cash:=j.cash ++ ps}
  rw [equal k j sc dc,equal (earlierCash w k) (earlierCash w j) sc (by simp only [earlierCash,k,ec])]

end Dogma.Cession.Prospect.Individual
