import Dogma.StageExchangeBalance

set_option autoImplicit false




namespace Dogma.Exchange.Batch.StageExchange
open ServiceStage (View value earned scheduled moneyGap bound ShortSupply)
open TierPrice (Bound Verdict Entitled Outer Unknown)

structure Report where
  rows : View
  original : Bond
  equivalent : Nat
  outstanding : Nat
  forAccepted : Option Bond
  dueNow : Option Bond
  suspend : Option Bound
  abandon : Option Bound
  deriving Repr, DecidableEq

def report (f : Input) (w : View) (t : Moment) (v : Reading) : Report :=
  ⟨w, f.work, value w, f.work.units - w.z.paid, due f w, payable f t w,
    bound f.a w t .buyer v .suspend, bound f.a w t .buyer v .abandon⟩

def evaluate (f : Input) (t : Moment) (v : Reading) :=
  (read f t).map fun w => report f w t v

def Report.test (o : Report) (who : Person) (r : Remedy) (n : Nat) :=
  let k := match r with
    | .suspend => o.suspend
    | .abandon => o.abandon
  if who == o.original.debtor then k.map (fun b => b.test n) else none

def choose (f : Input) (t : Moment) (who : Person) (v : Reading) (r : Remedy) (n : Nat) :=
  (evaluate f t v).bind fun o => o.test who r n



def Answer (f : Input) (w : View) (t : Moment) (who : Person) (v : Reading)
    (r : Remedy) (n : Nat) (z : Verdict) :=
  let b := ServiceStage.basis f.a w t
  let l := cap f.a.order.rules r
  who = f.work.debtor ∧ StagePrices.Scope f.a w.sheet .buyer ∧
  match z with
  | .allowed => Entitled b v r l n
  | .unresolved => Outer b l n ∧ Unknown v r l
  | .excluded => ¬Entitled b v r l n ∧ ¬(Outer b l n ∧ Unknown v r l)

theorem test_iff (f w t who v r n z) :
    (report f w t v).test who r n = some z ↔ Answer f w t who v r n z := by
  have eq : (report f w t v).test who r n =
      if who == f.work.debtor then (bound f.a w t .buyer v r).map (fun k => k.test n)
      else none := by cases r <;> rfl
  rw [eq]
  by_cases actor : who = f.work.debtor
  · cases q : StagePrices.inScope f.a w.sheet .buyer <;> cases z <;>
      simp [actor,Answer,bound,← StagePrices.scope_iff,q,(TierPrice.bounds_iff ..).1,
        (TierPrice.bounds_iff ..).2,TierPrice.excluded_iff]
  · simp [actor,Answer]

theorem choice_iff (f t who v r n z) :
    choose f t who v r n = some z ↔ ∃ w, Facts f t w ∧ Answer f w t who v r n z := by
  cases j : read f t <;> simp [choose,evaluate,← read_iff,j,test_iff]



theorem joint_iff (f t who v r n z w k b x y) :
    (∃ o, evaluate f t v = some o ∧ o.rows = w ∧ o.original = f.work ∧
      o.equivalent = k ∧ o.outstanding = b ∧ o.forAccepted = x ∧ o.dueNow = y ∧
      o.test who r n = some z) ↔
    Facts f t w ∧ TierPrice.total w.sheet.kept = k ∧ w.z.paid + b = f.work.units ∧
      PartOf f.work (value w - w.z.paid) x ∧
      (∃ m, ServiceStage.Charged (fun row => row.dates.money.earlier t = true) w.kept
        w.z.paid m ∧ PartOf f.work m y) ∧ Answer f w t who v r n z := by
  cases j : read f t with
  | none => simp [evaluate,← read_iff,j]
  | some u =>
    have h := (read_iff ..).mp j
    have debt : f.work.units - u.z.paid = b ↔ u.z.paid + b = f.work.units := by
      have := h.2.2.2; omega
    have dates := payable_iff f t y
    simp only [← read_iff,j,Option.map,Option.some.injEq,exists_eq_left'] at dates
    by_cases e : u = w
    · subst w
      simp only [evaluate,j,Option.map,Option.some.injEq,exists_eq_left',test_iff,
        ← read_iff]
      simp only [report,debt,dates,← debt_iff,true_and]
      rfl
    · simp [evaluate,← read_iff,j,report,e]

variable {f : Input} {w : View} {t : Moment}

theorem onFile (h : Facts f t w) (who v r n z) :
    choose f t who v r n = some z ↔ Answer f w t who v r n z := by
  simp [choice_iff,← read_iff,(read_iff ..).mpr h]

private theorem phase (h : Facts f t w) :
    (ServiceStage.basis f.a w t).phase = .short ↔ w.z.taken < f.a.qty ∧
      ∃ x ∈ w.rest, x.dates.supply.earlier t = true := by
  have size := (conserve h).1
  by_cases k : w.z.taken = f.a.qty
  · simp [ServiceStage.basis,calendar h,k]
  · have lt : w.z.taken < f.a.qty := by omega
    simp [ServiceStage.basis,calendar h,k,lt,List.any_eq_true,ServiceStage.lotPast]



theorem author_iff (h : Facts f t w) (who r n) (plain : cap f.a.order.rules r = {}) :
    choose f t who .author r n = some .allowed ↔
      who = f.work.debtor ∧ ShortSupply f.a w t ∧ 0 < n ∧ n ≤ moneyGap w t := by
  have lim := ServiceStage.protection (f := f.toFile) (calendar h) w t
  have rest : (ServiceStage.basis f.a w t).remaining = scheduled f.a w t := by simp [ServiceStage.basis,calendar h]
  have gap : (ServiceStage.basis f.a w t).missing = moneyGap w t := by simp [ServiceStage.basis,calendar h]
  rw [onFile h]
  simp [Answer,Entitled,Outer,Unknown,phase h,rest,gap,StagePrices.Scope,ShortSupply,
    calendar h,divided h,plain,show w.sheet.z = w.z from rfl,and_assoc]
  intros; omega




def operation (f : Input) (t : Moment) (i : Nat) (who : Person) (r : Remedy) (n : Nat) :=
  (evaluate f t .author).map fun o =>
    (TierPrice.pendingDebt o.original (ServiceStage.specific f.a o.rows t i), o.test who r n)

theorem operation_iff (f t i who r n x) (plain : cap f.a.order.rules r = {}) :
    operation f t i who r n = some (x,some .allowed) ↔
      ∃ w, Facts f t w ∧ who = f.work.debtor ∧ ShortSupply f.a w t ∧
        (∃ m, ServiceStage.Charged (fun row => row.number = i ∧ row.dates.money.earlier t = true)
          w.kept w.z.paid m ∧ PartOf f.work m x) ∧
        0 < n ∧ ∃ k, ServiceStage.Charged (fun row => row.dates.money.earlier t = true ∧
          row.dates.supply.earlier t = true) w.rest (w.z.paid - value w) k ∧ n ≤ k := by
  cases j : read f t with
  | none => simp [operation,evaluate,← read_iff,j]
  | some w =>
    have h := (read_iff ..).mp j
    have e := author_iff h who r n plain
    simp only [choose,evaluate,j,Option.map,Option.bind] at e
    have g : ServiceStage.Released f.a w .seller := .inl (by simp [calendar h])
    have cost := ServiceStage.specific_iff f.a w t i
    simp only [operation,evaluate,j,Option.map,Option.some.injEq,Prod.mk.injEq,e,
      ← read_iff,exists_eq_left',← debt_iff,← ServiceStage.gap_iff,
      ← (fun m => cost m g),value]
    simp [report,and_assoc,and_left_comm,and_comm]



theorem limit_iff (h : Facts f t w) (all : Elapsed w t) (who r n)
    (plain : cap f.a.order.rules r = {}) :
    choose f t who .author r n = some .allowed ↔ who = f.work.debtor ∧
      0 < w.z.taken ∧ w.z.taken < f.a.qty ∧ 0 < n ∧
      w.z.paid + n ≤ f.work.units ∧ value w + n ≤ f.work.units := by
  have hit (lt : w.z.taken < f.a.qty) : ∃ x ∈ w.rest, x.dates.supply.earlier t = true := by
    have sz := (conserve h).1
    cases e : w.rest with
    | nil => simp [e] at sz; omega
    | cons x xs =>
      have m : x ∈ w.rest := by simp [e]
      exact ⟨x,List.Mem.head _,(all x (List.mem_append_of_mem_right _ m)).2⟩
  rw [author_iff h who r n plain,(elapsed h all).2.2]
  simp only [ShortSupply,divided h,true_and,room,Nat.le_min]
  constructor
  · rintro ⟨a,⟨p,q,_⟩,l,m,u⟩; exact ⟨a,p,q,l,by omega,by omega⟩
  · rintro ⟨a,p,q,l,m,u⟩; exact ⟨a,⟨p,q,hit q⟩,l,by omega,by omega⟩

theorem readings (h : Facts f t w) (short : ShortSupply f.a w t)
    (plain : f.a.order.rules = {}) (n : Nat) :
    (choose f t f.work.debtor .narrow .abandon n = some .allowed ↔
      0 < n ∧ n ≤ moneyGap w t) ∧
    (choose f t f.work.debtor .narrow .suspend n = some .unresolved ↔
      0 < n ∧ n ≤ scheduled f.a w t) ∧
    choose f t f.work.debtor .narrow .suspend n ≠ some .allowed ∧
    (choose f t f.work.debtor .plusFull .suspend n = some .allowed ↔
      0 < n ∧ n ≤ scheduled f.a w t) := by
  have lim := ServiceStage.protection (f := f.toFile) (calendar h) w t
  have s := (phase h).mpr short.2.2
  have scope : StagePrices.Scope f.a w.sheet .buyer :=
    ⟨divided h,.inr ⟨rfl,by simp [calendar h],short.2.1⟩⟩
  have rest : (ServiceStage.basis f.a w t).remaining = scheduled f.a w t := by simp [ServiceStage.basis,calendar h]
  have gap : (ServiceStage.basis f.a w t).missing = moneyGap w t := by simp [ServiceStage.basis,calendar h]
  simp only [Ne,onFile h]
  simp [Answer,scope,Entitled,Outer,Unknown,s,rest,gap,plain,cap]
  omega



def project (f : Input) (t : Moment) (who : Person) (v : Reading) (r : Remedy) (n : Nat) :=
  (evaluate f t v).bind fun o =>
    if o.test who r n == some .allowed then some (exercise r o.outstanding n) else none

theorem project_iff (f t who v r n e) :
    project f t who v r n = some e ↔
    ∃ w, Facts f t w ∧ Answer f w t who v r n .allowed ∧
      exercise r (f.work.units - w.z.paid) n = e := by
  cases j : read f t with
  | none => simp [project,evaluate,← read_iff,j]
  | some w =>
    simp only [project,evaluate,j,Option.map,Option.bind,← read_iff,
      Option.some.injEq,exists_eq_left',beq_iff_eq]
    rw [← test_iff]
    split <;> simp_all [report]

theorem protectedWork (h : Facts f t w) {who r n e}
    (plain : cap f.a.order.rules r = {}) (ok : project f t who .author r n = some e) :
    ServiceStage.balance w ≤ e.kept ∧
    w.z.paid + e.kept + e.postponed + e.extinguished = f.work.units ∧
    (r = .suspend → e.postponed = n ∧ e.extinguished = 0) ∧
    (r = .abandon → e.postponed = 0 ∧ e.extinguished = n) := by
  rw [project_iff] at ok
  simp only [← read_iff,(read_iff ..).mpr h,Option.some.injEq,exists_eq_left'] at ok
  obtain ⟨a,rfl⟩ := ok
  have act := (onFile h ..).mpr a
  have le := ((author_iff h who r n plain).mp act).2.2.2
  have lim : moneyGap w t ≤ TierPrice.total w.sheet.rest - (w.z.paid - value w) :=
    ServiceStage.charge_le (ServiceStage.bothPast t) w.rest _
  have sum := (conserve h).2.1
  have paid := h.2.2.2
  cases r <;> simp [ServiceStage.balance,exercise] <;> omega



theorem maximum (h : Facts f t w) (all : Elapsed w t)
    (short : ServiceStage.ShortSupply f.a w t) (r) (plain : cap f.a.order.rules r = {}) :
    let k := room f w
    (choose f t f.work.debtor .author r k = some .allowed ↔ 0 < k) ∧
    choose f t f.work.debtor .author r (k+1) = some .excluded ∧
    (0 < k → ∃ e, project f t f.work.debtor .author r k = some e ∧
      e.kept = ServiceStage.balance w) := by
  have scope : StagePrices.Scope f.a w.sheet .buyer :=
    ⟨divided h,.inr ⟨rfl,by simp [calendar h],short.2.1⟩⟩
  have yes (n) : choose f t f.work.debtor .author r n = some .allowed ↔
      0 < n ∧ n ≤ room f w := by
    simp [author_iff h _ _ _ plain,short,(elapsed h all).2.2]
  have no (n) : choose f t f.work.debtor .author r n = some .excluded ↔
      ¬choose f t f.work.debtor .author r n = some .allowed := by
    simp [onFile h,Answer,scope,Unknown]
  refine ⟨by simp [yes],by simp [no,yes],?_⟩
  intro pos
  have a := (onFile h ..).mp ((yes _).mpr ⟨pos,Nat.le_refl _⟩)
  refine ⟨_,(project_iff ..).mpr ⟨w,h,a,rfl⟩,?_⟩
  have eq := (conserve h).2.2.1
  cases r <;> simp only [exercise] <;> omega




theorem scaledChoice_iff (f t k who v r n z) :
    ((toWork f k).bind fun g => choose g t who v r n) = some z ↔
    0 < k ∧ ∃ ps : List Nat, ps.map (· * k) = f.a.prices ∧
      let g : Input := {f with a := {f.a with prices := ps}}
      ∃ w, Facts g t w ∧ Answer g w t who v r n z := by
  simp only [Option.bind_eq_some,toWork_iff,choice_iff]
  constructor
  · rintro ⟨g,⟨pos,ps,eq,rfl⟩,rest⟩
    exact ⟨pos,ps,eq,rest⟩
  · rintro ⟨pos,ps,eq,rest⟩
    exact ⟨_,⟨pos,ps,eq,rfl⟩,rest⟩

end Dogma.Exchange.Batch.StageExchange
