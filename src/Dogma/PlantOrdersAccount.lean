import Dogma.PlantOrdersCapacity





set_option autoImplicit false
namespace Dogma.Injury.Preparation.PlantOrders
open Obligations.Damages (Trading)
open Production.Supply (atDate occasion)

structure Market where
  demand : Nat
  unitPrice : Nat
  fixed : Nat
  deriving DecidableEq

structure Input where
  book : Book
  budget : Budget
  main : Market
  others : List Market



def trial (i : Input) (cap fee : Nat) (m : Market) : Situation :=
  ⟨m.demand,m.unitPrice,m.fixed,(ownLine i.book).toNat,cap,fee⟩

def study (i : Input) (xs : List Situation) : Sample :=
  let f := i.book.file
  ⟨f.debt,f.project,active f,f.cut,xs⟩

def indication (i : Input) (z : Plan) (xs : List Situation) :=
  if z ∈ plans i.book .documented i.budget then
    Shift.evidenced i.book.file (study i xs)
  else none



def Indicated (i : Input) (z : Plan) (xs : List Situation) (q : Option Bool) :=
  let f := i.book.file
  let ok := FitsPlan i.book .documented i.budget z ∧
    Shift.Backed f (study i xs) ∧ Fits f (study i xs)
  (q = some true ↔ ok ∧ losses xs < gains xs) ∧
  (q = some false ↔ ok ∧ gains xs ≤ losses xs)

theorem indication_iff (i z xs q) : indication i z xs = q ↔ Indicated i z xs q := by
  have spec : Indicated i z xs (indication i z xs) := by
    simp only [Indicated, indication, Defects.if_result, Shift.increase, Shift.noIncrease,
      plans_iff, and_assoc]
    exact ⟨Iff.rfl,Iff.rfl⟩
  constructor
  · rintro rfl
    exact spec
  intro h
  have ht := spec.1.trans h.1.symm
  have hf := spec.2.trans h.2.symm
  generalize indication i z xs = k at ht hf ⊢
  cases k with
  | none =>
    cases q with
    | none => rfl
    | some v => cases v <;> simp_all
  | some v =>
    cases v
    · exact (hf.mp rfl).symm
    · exact (ht.mp rfl).symm

structure Answer where
  notes : List Note
  left : Nat
  right : Nat
  spend : Nat
  trade : Trading
  lost : Nat
  worlds : List Situation
  backed : Option Bool
  deriving DecidableEq

def output (a : Answer) := a.left + a.right

def balance (i : Input) (z : Plan) : Trading :=
  let old := i.book.order.ordinary
  ⟨min i.main.demand (capacity z) * i.main.unitPrice,
    i.main.fixed + charge i.budget z,old.actualRevenue,old.actualCosts⟩

def account (i : Input) (z : Plan) : Answer :=
  let xs := (i.main :: i.others).map (trial i (capacity z) (charge i.budget z))
  let t := balance i z
  ⟨received i.book.file, units z.left, units z.right, charge i.budget z,
    t,t.shortfall,xs,indication i z xs⟩



def Matches (i : Input) (z : Plan) (a : Answer) :=
  a.notes = received i.book.file ∧ a.left = units z.left ∧ a.right = units z.right ∧
  a.spend = price z.left + price z.right + (if output a = 2 then i.budget.joint else 0) ∧
  a.trade.expectedRevenue = min i.main.demand (output a) * i.main.unitPrice ∧
  a.trade.expectedCosts = i.main.fixed + a.spend ∧
  a.trade.actualRevenue = i.book.order.ordinary.actualRevenue ∧
  a.trade.actualCosts = i.book.order.ordinary.actualCosts ∧
  Value.reaches a.trade a.lost ∧ (∀ n, Value.reaches a.trade n → a.lost ≤ n) ∧
  a.worlds = (i.main :: i.others).map (trial i (output a) a.spend) ∧
  Indicated i z a.worlds a.backed

theorem account_iff (i z a) : account i z = a ↔ Matches i z a := by
  constructor
  · rintro rfl
    have k := (Value.exact (balance i z) _).mp rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,k.1,k.2,rfl,(indication_iff ..).mp rfl⟩
  rintro ⟨ns,l,r,s,x,y,c,d,p,m,w,e⟩
  have q : output a = capacity z := by rw [output,l,r]; rfl
  rw [q] at s x w
  have fee : a.spend = charge i.budget z := s
  rw [fee] at y w
  have t : a.trade = balance i z := by
    rw [← show Trading.mk a.trade.expectedRevenue a.trade.expectedCosts
      a.trade.actualRevenue a.trade.actualCosts = a.trade from rfl, x,y,c,d]
    rfl
  have miss := (Value.exact _ _).mpr ⟨p,m⟩
  have signal := (indication_iff ..).mpr e
  rw [t] at miss
  rw [w] at signal
  cases a
  simp only at ns l r fee t miss w signal
  simp only [account, ns,l,r,fee,t,miss,w,signal]

def solve (i : Input) (v : View) :=
  if check i.book then (plans i.book v i.budget).map (account i) else []

def Compatible (i : Input) (v : View) (a : Answer) :=
  Valid i.book ∧ ∃ z, FitsPlan i.book v i.budget z ∧ Matches i z a

theorem solve_iff (i v a) : a ∈ solve i v ↔ Compatible i v a := by
  simp only [solve, Compatible, ← check_iff, ← plans_iff, ← account_iff]
  cases check i.book <;> simp [List.mem_map]

theorem exists_iff (i v) : (∃ a, Compatible i v a) ↔ Valid i.book := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  intro h
  exact ⟨account i idle,h,idle,(plans_iff ..).mp (idle_mem ..),(account_iff ..).mp rfl⟩

theorem attainableTwo (i v) :
    (∃ a ∈ solve i v, output a = 2) ↔
    Valid i.book ∧ ∃ z ∈ plans i.book v i.budget, capacity z = 2 := by
  simp only [solve_iff, Compatible, ← account_iff, ← plans_iff]
  constructor
  · rintro ⟨_,⟨ok,z,m,rfl⟩,q⟩
    exact ⟨ok,z,m,q⟩
  rintro ⟨ok,z,m,q⟩
  exact ⟨_,⟨ok,z,m,rfl⟩,q⟩



def frontier (i : Input) (v : View) (score : Answer → Nat) :=
  account i (best (fun z => score (account i z)) (plans i.book v i.budget))

theorem sharp (i v score) (h : Valid i.book) :
    frontier i v score ∈ solve i v ∧
    ∀ a, Compatible i v a → score a ≤ score (frontier i v score) := by
  obtain ⟨m,k⟩ := optimum (fun z => score (account i z)) i.book v i.budget
  refine ⟨(solve_iff ..).mpr ⟨h,_,m,(account_iff ..).mp rfl⟩,?_⟩
  rintro a ⟨_,z,p,q⟩
  rw [← (account_iff ..).mpr q]
  exact k z p



theorem onePlan (i v a) (h : Compatible i v a) (x : Situation) (m : x ∈ a.worlds) :
    x.prepared = output a ∧ x.outlay = a.spend ∧ x.ordinary = (ownLine i.book).toNat ∧
    x.prepared ≤ 2 ∧ x.outlay ≤ i.budget.limit := by
  obtain ⟨_,z,p,hz⟩ := h
  rw [← (account_iff ..).mpr hz] at m ⊢
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,rfl,rfl,ceiling z,p.2.2.2⟩

theorem chanceIncrease (i v a) (h : Compatible i v a) :
    a.backed = some true ↔
    (∃ z, FitsPlan i.book .documented i.budget z ∧ Matches i z a) ∧
    Shift.Backed i.book.file (study i a.worlds) ∧ Fits i.book.file (study i a.worlds) ∧
    wins false a.worlds < wins true a.worlds := by
  rw [improved]
  constructor
  · intro k
    obtain ⟨_,z,_,m⟩ := h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,j⟩ := id m
    obtain ⟨⟨p,b,f⟩,g⟩ := j.1.mp k
    exact ⟨⟨z,p,m⟩,b,f,g⟩
  rintro ⟨⟨z,p,m⟩,b,f,g⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,j⟩ := m
  exact j.1.mpr ⟨⟨p,b,f⟩,g⟩



theorem supply (i v a) (h : Compatible i v a) (pos : 0 < output a) :
    atDate {i.book.order with ordinary := a.trade} = some a.lost := by
  obtain ⟨ok,z,fit,ans⟩ := h
  have chain : Production.Plan.Covers i.book.order.seen i.book.order.pact
      i.book.order.equipment i.book.order.job i.book.order.switches := by
    rw [output,ans.2.1,ans.2.2.1] at pos
    by_cases l : 0 < units z.left
    · exact cover _ _ _ ok fit.1 l
    exact cover _ _ _ ok fit.2.1 (by omega)
  obtain ⟨⟨j,mode⟩,g,r,t,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,p,m,_⟩ := ans
  apply (occasion ..).mpr
  refine ⟨g,r,?_,t,?_,p,m⟩
  · simp [Production.Supply.difference,mode]
  simpa only [Production.Supply.resources,mode] using chain

theorem documented_iff (i a) :
    a ∈ solve i .documented ↔
      a ∈ solve i .actual ∧ ∃ z, FitsPlan i.book .documented i.budget z ∧ Matches i z a := by
  simp only [solve_iff, Compatible]
  constructor
  · rintro ⟨h,z,p,m⟩
    have k := documentedActual _ _ _ ((plans_iff ..).mpr p)
    exact ⟨⟨h,z,(plans_iff ..).mp k,m⟩,z,p,m⟩
  exact fun k => ⟨k.1.1,k.2⟩




theorem later (i : Input) (v a) (h : Compatible i v a) (t k : Moment)
    (acts : i.book.file.untilTime.through t = true) (news : i.book.file.cut.through k = true)
    (valid : Valid (atCuts i.book t k)) :
    ∃ d ∈ solve {i with book := atCuts i.book t k} v, d.left = a.left ∧ d.right = a.right ∧
      d.spend = a.spend ∧ d.trade = a.trade ∧ d.lost = a.lost ∧ d.worlds = a.worlds := by
  obtain ⟨_,z,p,m⟩ := h
  have k' := extend acts news i.book v i.budget z ((plans_iff ..).mpr p)
  rw [← (account_iff ..).mpr m]
  exact ⟨_,(solve_iff ..).mpr ⟨valid,z,(plans_iff ..).mp k',(account_iff ..).mp rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩




def foregone (a : Answer) :=
  (a.trade.expectedRevenue - a.trade.expectedCosts) -
    (a.trade.actualRevenue - a.trade.actualCosts)

theorem income (i v a) (h : Compatible i v a) :
    foregone a = profit (trial i (output a) a.spend i.main) true -
      (a.trade.actualRevenue - a.trade.actualCosts) ∧
    foregone a ≤ a.lost ∧
    (a.trade.actualCosts ≤ a.trade.actualRevenue → foregone a = a.lost) ∧
    (output a = 0 → foregone a = 0) := by
  obtain ⟨_,_,_,_,_,_,_,r,c,_,_,p,m,_⟩ := h
  rw [← (Value.exact ..).mpr ⟨p,m⟩,Trading.shortfall]
  simp only [foregone,profit,trial,if_true,r,c]
  refine ⟨True.intro,by omega,by omega,?_⟩
  intro q
  simp [q]




theorem wins_le (i : Input) (k p q : Nat) (fee : p ≤ q) (xs : List Market) :
    wins true (xs.map (trial i k q)) ≤ wins true (xs.map (trial i k p)) := by
  unfold wins
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have keep : earns (trial i k q x) true = true → earns (trial i k p x) true = true := by
      simp only [earns_iff,trial,if_true]
      omega
    simp only [List.map_cons,count]
    apply Nat.add_le_add _ ih
    by_cases hq : earns (trial i k q x) true = true
    · rw [if_pos hq,if_pos (keep hq)]
      exact Nat.le_refl _
    rw [if_neg hq]
    exact Nat.zero_le _

theorem economical (i v a d) (ha : Compatible i v a) (hd : Compatible i v d)
    (eq : output a = output d) (pay : d.spend ≤ a.spend) :
    foregone a ≤ foregone d ∧ a.lost ≤ d.lost ∧ wins true a.worlds ≤ wins true d.worlds := by
  obtain ⟨_,_,_,_,_,_,_,ra,ca,xa,ya,pa,ma,wa,_⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,rd,cd,xd,yd,pd,md,wd,_⟩ := hd
  rw [← (Value.exact ..).mpr ⟨pa,ma⟩,← (Value.exact ..).mpr ⟨pd,md⟩]
  simp only [foregone, Trading.shortfall, ra,ca,xa,ya,rd,cd,xd,yd,wa,wd,eq]
  exact ⟨by omega,by omega,wins_le i _ _ _ pay _⟩

def saving (u : Budget) (l r : Nat) (a : Answer) :=
  if a.left = l ∧ a.right = r then u.limit + 1 - a.spend else 0

def least (i : Input) (v : View) (l r : Nat) :=
  frontier i v (saving i.budget l r)

theorem leastPair (i v a) (h : Compatible i v a) :
    let d := least i v a.left a.right
    Compatible i v d ∧ d.left = a.left ∧ d.right = a.right ∧ d.spend ≤ a.spend := by
  obtain ⟨m,k⟩ := sharp i v (saving i.budget a.left a.right) h.1
  have ge := k a h
  have lim : a.spend ≤ i.budget.limit := by
    obtain ⟨_,_,p,e⟩ := h
    rw [← (account_iff ..).mpr e]
    exact p.2.2.2
  let d := least i v a.left a.right
  change saving i.budget a.left a.right a ≤ saving i.budget a.left a.right d at ge
  simp only [saving, and_self, if_true] at ge
  refine ⟨(solve_iff ..).mp m,?_⟩
  split at ge
  · rename_i e
    exact ⟨e.1,e.2,show d.spend ≤ a.spend by omega⟩
  omega

def Targets (l r budget gain gap successes : Nat) (a : Answer) :=
  a.left = l ∧ a.right = r ∧ a.spend ≤ budget ∧ gain ≤ foregone a ∧
    gap ≤ a.lost ∧ successes ≤ wins true a.worlds




theorem boundary (i v l r budget gain gap successes) :
    (∃ a, Compatible i v a ∧ Targets l r budget gain gap successes a) ↔
    Valid i.book ∧ Targets l r budget gain gap successes (least i v l r) := by
  constructor
  · rintro ⟨a,h,rfl,rfl,p,f,g,w⟩
    obtain ⟨d,el,er,c⟩ := leastPair i v a h
    have eq : output a = output (least i v a.left a.right) := by
      rw [output, output, el, er]
    obtain ⟨le,ge,we⟩ := economical _ _ _ _ h d eq c
    exact ⟨h.1,el,er,Nat.le_trans c p,Nat.le_trans f le,Nat.le_trans g ge,Nat.le_trans w we⟩
  rintro ⟨ok,k⟩
  exact ⟨_,(solve_iff ..).mp (sharp i v (saving i.budget l r) ok).1,k⟩

end Dogma.Injury.Preparation.PlantOrders
