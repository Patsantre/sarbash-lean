import Dogma.TierPriceMeasures

set_option autoImplicit false
namespace Dogma.Exchange.Batch.TierPrice




def own (a : Table) : Side → Bond
  | .seller => a.order.lot
  | .buyer => a.order.cash

inductive Route where
  | regular | reversed
  deriving Repr, DecidableEq

def route (a : Table) (s : Side) :=
  if firstOwed a.order s then Route.reversed else .regular

def lead (a : Table) (xs : Entries) (s : Side) (willing : Bool) (x : Item Delivery) :=
  if willing && (read a xs x.time == some ⟨0,0⟩) && (own a s).direct x &&
      offerable a.order xs x && withinDay a.order (x::xs) x.time &&
      decide (x.what.units ≤ (own a s).units)
  then some (route a s) else none

def MayLead (a : Table) (xs : Entries) (s : Side) (willing : Bool) (x : Item Delivery) :=
  willing = true ∧ Facts a xs x.time ⟨0,0⟩ ∧ Qualifies (own a s) x ∧
  (Qualifies a.order.cash x ∧ (a.order.divisiblePrice = true ∨ x.what.units = a.face) ∨
    ∃ k, Received a.order.lot x.time (prior xs x) k ∧
      Instalments.Due (policy a.order) {a.order.lot with units:=a.qty-k} x) ∧
  Daily a.order (x::xs) x.time ∧ x.what.units ≤ (own a s).units

theorem lead_iff (a xs s w x q) :
    lead a xs s w x = some q ↔ MayLead a xs s w x ∧ route a s = q := by
  have guard :
      (w && (read a xs x.time == some ⟨0,0⟩) && (own a s).direct x &&
        offerable a.order xs x && withinDay a.order (x::xs) x.time &&
        decide (x.what.units ≤ (own a s).units)) = true ↔ MayLead a xs s w x := by
    simp [MayLead,read_iff,direct_iff,calendar_iff,offerable_iff,Table.face,Table.qty,and_assoc]
  unfold lead
  split <;> simp_all

theorem eitherSide (a xs w g p) :
    (lead a xs .seller w g = some .reversed ↔
      MayLead a xs .seller w g ∧ a.order.sequence = .advance) ∧
    (lead a xs .buyer w p = some .reversed ↔
      MayLead a xs .buyer w p ∧ a.order.sequence ≠ .advance) ∧
    (lead a xs .seller w g = some .regular ↔
      MayLead a xs .seller w g ∧ a.order.sequence ≠ .advance) ∧
    (lead a xs .buyer w p = some .regular ↔
      MayLead a xs .buyer w p ∧ a.order.sequence = .advance) := by
  simp [lead_iff,route,firstOwed]



structure Showing where
  tendered : Nat
  handed : Nat
  deriving Repr, DecidableEq

def showing (a : Table) (xs : Entries) (t : Moment) (s : Side) (e : EvidenceAtTrial) :=
  Showing.mk (additional .tender a.order (own a s) xs t e)
    (additional .handed a.order (own a s) xs t e)

def backed (a : Table) (z : Totals) (x : Claim) :=
  let y := account a z
  match x.side with
  | .seller => decide (x.amount ≤ y.payment.openAmount)
  | .buyer => decide (x.amount ≤ y.covered - z.taken)

def credited (z : Totals) : Side → Nat
  | .seller => z.paid
  | .buyer => z.taken



def hearing (a : Table) (z : Totals) (t : Moment) (x : Claim) :=
  let o := a.order
  if !allowedClaim o x then Answer.wrongParty
  else if x.amount = 0 ∨ (sued o x.side).units - credited z x.side < x.amount then .amount
  else if !input o x.side z t then .early
  else if backed a z x then .pass else .insufficient

def addressed (a : Table) (x : Claim) :=
  let b := sued a.order x.side
  b.deal = x.deal ∧ b.key = x.key ∧ b.creditor = x.fromPerson ∧ b.debtor = x.against

def Coverage (a : Table) (z : Totals) (s : Side) (n : Nat) :=
  match s with
  | .seller => z.paid+n ≤ total (a.prices.take z.taken)
  | .buyer => z.taken+n ≤ a.qty ∧ total (a.prices.take (z.taken+n)) ≤ z.paid

variable {a : Table} {xs : Entries} {t : Moment} {z : Totals}

theorem backed_iff (h : Facts a xs t z) (x : Claim) (pos : 0 < x.amount) :
    backed a z x = true ↔ Coverage a z x.side x.amount := by
  cases s : x.side with
  | seller =>
    simp only [backed,s,Coverage,account,settle,decide_eq_true_eq,← (cut _ _).1]
    omega
  | buyer =>
    simp only [backed,s,Coverage,account,decide_eq_true_eq,← (cut _ _).1,← h.1.2.2.2.1,
      ← bought_iff]
    omega

def Within (a : Table) (z : Totals) (x : Claim) :=
  0 < x.amount ∧ credited z x.side + x.amount ≤ (sued a.order x.side).units



def Grounds (a : Table) (z : Totals) (t : Moment) (x : Claim) : Answer → Prop
  | .wrongParty => ¬addressed a x
  | .amount => addressed a x ∧ ¬Within a z x
  | .early => addressed a x ∧ Within a z x ∧ input a.order x.side z t = false
  | .insufficient => addressed a x ∧ Within a z x ∧ input a.order x.side z t = true ∧
      ¬Coverage a z x.side x.amount
  | .pass => addressed a x ∧ Within a z x ∧ input a.order x.side z t = true ∧
      Coverage a z x.side x.amount
  | .suspension => False

theorem grounds_iff (h : Facts a xs t z) (x : Claim) (w : Answer) :
    hearing a z t x = w ↔ Grounds a z t x w := by
  have who : allowedClaim a.order x = true ↔ addressed a x := by
    simp [allowedClaim,addressed,and_assoc]
  have amt : (x.amount = 0 ∨ (sued a.order x.side).units - credited z x.side < x.amount) ↔
      ¬Within a z x := by unfold Within; omega
  dsimp only [hearing]
  cases u : allowedClaim a.order x with
  | false =>
    have wrong : ¬addressed a x := by rw [← who,u]; simp
    cases w <;> simp [Grounds,wrong]
  | true =>
    have ok := who.mp u
    by_cases fits : Within a z x
    · have pos := fits.1
      cases w <;> cases d : input a.order x.side z t <;> cases p : backed a z x <;>
        simp [Grounds,ok,fits,amt,← backed_iff h x pos,d,p]
    · cases w <;> simp [Grounds,ok,fits,amt]

theorem hearing_iff (h : Facts a xs t z) (x : Claim) :
    hearing a z t x = .pass ↔ addressed a x ∧ 0 < x.amount ∧
      input a.order x.side z t = true ∧ Coverage a z x.side x.amount := by
  have le : Coverage a z x.side x.amount →
      credited z x.side + x.amount ≤ (sued a.order x.side).units := by
    cases x.side with
    | seller =>
      have sub := cut a.prices z.taken
      have eq := h.1.2.2.2.2.1
      change z.paid+x.amount ≤ total (a.prices.take z.taken) → z.paid+x.amount ≤ a.face
      omega
    | buyer => exact fun u => u.1
  rw [grounds_iff h,Grounds]
  constructor
  · rintro ⟨u,p,m,c⟩
    exact ⟨u,p.1,m,c⟩
  · rintro ⟨u,p,m,c⟩
    exact ⟨u,⟨p,le c⟩,m,c⟩

structure Result where
  calculation : Report
  evidence : Showing
  status : Answer
  deriving Repr, DecidableEq

def evaluate (a : Table) (xs : Entries) (t : Moment) (v : Reading)
    (e : EvidenceAtTrial) (x : Claim) : Option Result := do
  if !EventKeys.distinct (trialKeys xs e none t) then none else
  let y ← inspect a xs t v
  some ⟨y,showing a xs t x.side e,hearing a y.statement.received t x⟩

theorem assembled (a xs t v e x y) :
    evaluate a xs t v e x = some y ↔
      EventKeys.Unique (trialKeys xs e none t) ∧
      (∃ u, Facts a xs t u ∧ Corresponds a u y.calculation.statement ∧
        y.calculation.basis = basis a u t ∧
        ∀ r, y.calculation.bound r = limit y.calculation.basis v r (cap a.order.rules r)) ∧
      y.evidence = showing a xs t x.side e ∧
      y.status = hearing a y.calculation.statement.received t x := by
  rw [← inspect_iff,← EventKeys.distinct_iff]
  cases y
  cases q : EventKeys.distinct (trialKeys xs e none t) <;> cases j : inspect a xs t v <;>
    simp [evaluate,q,j,bind,Option.bind,eq_comm] <;> rintro rfl <;> simp

theorem evaluate_iff (a xs t v e x y) :
    evaluate a xs t v e x = some y ↔
      EventKeys.Unique (trialKeys xs e none t) ∧
      y.evidence = showing a xs t x.side e ∧
      ∃ u, Facts a xs t u ∧ Corresponds a u y.calculation.statement ∧
        Grounds a u t x y.status ∧ y.calculation.basis = basis a u t ∧
        ∀ r, y.calculation.bound r = limit y.calculation.basis v r (cap a.order.rules r) := by
  rw [assembled]
  constructor
  · rintro ⟨keys,⟨u,h,c,b,l⟩,sh,st⟩
    rw [c.1] at st
    exact ⟨keys,sh,u,h,c,(grounds_iff h ..).mp st.symm,b,l⟩
  · rintro ⟨keys,sh,u,h,c,st,b,l⟩
    refine ⟨keys,⟨u,h,c,b,l⟩,sh,?_⟩
    rw [c.1]
    exact ((grounds_iff h ..).mpr st).symm



theorem joint_iff (a xs t v e x r n) :
    (∃ y, evaluate a xs t v e x = some y ∧ y.status = .pass ∧
      (y.calculation.bound r).test n = .allowed) ↔
    EventKeys.Unique (trialKeys xs e none t) ∧
    ∃ u, Facts a xs t u ∧ addressed a x ∧ 0 < x.amount ∧
      input a.order x.side u t = true ∧ Coverage a u x.side x.amount ∧
      Entitled (basis a u t) v r (cap a.order.rules r) n := by
  constructor
  · rintro ⟨y,run,pass,can⟩
    obtain ⟨keys,_,u,h,_,st,b,l⟩ := (evaluate_iff ..).mp run
    rw [pass] at st
    obtain ⟨who,sz,ready,cover⟩ := st
    rw [l,b,(bounds_iff ..).1] at can
    exact ⟨keys,u,h,who,sz.1,ready,cover,can⟩
  · rintro ⟨keys,u,h,who,pos,ready,cover,can⟩
    refine ⟨⟨report a u t v,showing a xs t x.side e,hearing a u t x⟩,?_,
      (hearing_iff h x).mpr ⟨who,pos,ready,cover⟩,?_⟩
    · exact (evaluate_iff ..).mpr ⟨keys,rfl,u,h,(account_iff h _).mp rfl,
        (grounds_iff h ..).mp rfl,rfl,fun q => by cases q <;> rfl⟩
    · have yes := (bounds_iff ..).1.mpr can
      cases r <;> exact yes

def court (a : Table) (xs : Entries) (t : Moment) (e : EvidenceAtTrial) (x : Claim) :=
  (evaluate a xs t .author e x).map Result.status

theorem trial (h : Facts a xs t z) (v e x) :
    (evaluate a xs t v e x).map Result.status =
      if EventKeys.distinct (trialKeys xs e none t) then some (hearing a z t x) else none := by
  cases d : EventKeys.distinct (trialKeys xs e none t) <;>
    simp [evaluate,inspect,d,(read_iff ..).mpr h,bind,Option.bind,report,account]

theorem court_iff (h : Facts a xs t z) (e x) :
    court a xs t e x = some .pass ↔
      EventKeys.Unique (trialKeys xs e none t) ∧ addressed a x ∧ 0 < x.amount ∧
      input a.order x.side z t = true ∧ Coverage a z x.side x.amount := by
  rw [court,trial h,← EventKeys.distinct_iff]
  split <;> simp_all [hearing_iff h]

theorem clean (h : Facts a xs t z) : EventKeys.Unique (trialKeys xs {} none t) := by
  simpa [trialKeys,EventKeys.opt,Option.filter] using
    Equivalent.addKeys h.2.2.1 [] .nil (by simp)

theorem pendingOnly (h : Facts a xs t z) (v e x)
    (ok : EventKeys.Unique (trialKeys xs e none t)) :
    (evaluate a xs t v e x).map Result.status = court a xs t {} x := by
  rw [court,trial h,trial h,(EventKeys.distinct_iff _).mpr ok,
    (EventKeys.distinct_iff _).mpr (clean h)]

theorem seller (h : Facts a xs t z) (n : Nat) :
    court a xs t {} (priceClaim a.order n) = some .pass ↔
      0 < n ∧ mature a.order z t = true ∧ z.paid+n ≤ total (a.prices.take z.taken) := by
  rw [court_iff h]
  simp [clean h,addressed,priceClaim,sued,input,Coverage]

theorem buyer (h : Facts a xs t z) (n : Nat) :
    court a xs t {} (goodsClaim a.order n) = some .pass ↔
      0 < n ∧ input a.order .buyer z t = true ∧ z.taken+n ≤ a.qty ∧
        total (a.prices.take (z.taken+n)) ≤ z.paid := by
  rw [court_iff h]
  simp [clean h,addressed,goodsClaim,sued,Coverage]

theorem beforeReceipt (h : Facts a xs t z) (e x)
    (no : (match x.side with | .seller => z.taken | .buyer => z.paid) = 0) :
    court a xs t e x ≠ some .pass := by
  rw [ne_eq,court_iff h]
  rintro ⟨_,_,pos,_,ok⟩
  cases s : x.side with
  | seller =>
    simp only [s,Coverage,← (cut _ _).1] at no ok
    rw [no,cost_zero] at ok
    omega
  | buyer =>
    simp only [s,Coverage,← (cut _ _).1] at no ok
    have bound := ok.1
    rw [← h.1.2.2.2.1] at bound
    have gt := strictCost _ h.1.2.2.2.2.2 0 _ (by omega) bound
    omega



theorem afterGoods (h : Facts a xs t z) (all : z.taken = a.qty) (n : Nat) :
    court a xs t {} (priceClaim a.order n) = some .pass ↔
      0 < n ∧ a.order.due.earlier t = true ∧ z.paid+n ≤ a.face := by
  rw [seller h,ready_iff,all,← h.1.2.2.2.2.1]
  have amt : total (a.prices.take a.qty) = total a.prices := by
    rw [← h.1.2.2.2.1,List.take_length]
  rw [amt]
  simp [Table.qty]

theorem afterCash (h : Facts a xs t z) (all : z.paid = a.face) (n : Nat) :
    court a xs t {} (goodsClaim a.order n) = some .pass ↔
      0 < n ∧ a.order.due.earlier t = true ∧ z.taken+n ≤ a.qty := by
  have pos : 0 < a.order.cash.units := (Package.allocated h.2).2.1
  have sub := cut a.prices (z.taken+n)
  have eq := h.1.2.2.2.2.1
  have paid : z.paid = a.order.cash.units := all
  have enough : total (a.prices.take (z.taken+n)) ≤ z.paid := by omega
  rw [buyer h]
  simp only [enough,and_true]
  simp [input,paid,pos]

def demand (a : Table) (s : Side) (n : Nat) :=
  match s with
  | .seller => priceClaim a.order n
  | .buyer => goodsClaim a.order n

theorem memberVolume (b : Bond) (e : Item Delivery) (ys : Entries) (u : Moment)
    (mem : e ∈ ys) (seenNow : e.time.through u = true) (q : b.direct e = true) :
    e.what.units ≤ volume b u ys := by
  induction ys with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst y
      simp [volume,seenNow,q,Nat.le_add_right]
    · rw [volume]
      exact Nat.le_trans (ih rest) (Nat.le_add_left ..)




theorem reversal (a : Table) (s : Side) (x : Item Delivery) (u t : Moment) (ys : Entries)
    (z : Totals) (n : Nat)
    (first : lead a ({x with time:=u}::ys) s true x = some .reversed)
    (all : x.what.units = (own a s).units)
    (later : x.time.earlier u = true) (visible : u.through t = true)
    (h : Facts a ({x with time:=u}::ys) t z) :
    let tape := {x with time:=u}::ys
    (s = .seller ∧ a.order.sequence = .advance ∨ s = .buyer ∧ a.order.sequence ≠ .advance) ∧
    x.time.earlier t = true ∧
    court a tape x.time {pending:=some x} (demand a s n) ≠ some .pass ∧
    (court a tape t {} (demand a s n) = some .pass ↔
      0 < n ∧ a.order.due.earlier t = true ∧ credited z s+n ≤ (sued a.order s).units) := by
  obtain ⟨⟨_,start,qual,_,_,_⟩,rev⟩ := (lead_iff ..).mp first
  have lo := memberVolume (own a s) {x with time:=u} ({x with time:=u}::ys) t
    (by simp) visible ((direct_iff _ x).mpr qual)
  change x.what.units ≤ _ at lo
  rw [all] at lo
  refine ⟨?_,?_,beforeReceipt start _ _ ?_,?_⟩
  · cases s <;> simpa [route,firstOwed] using rev
  · simp only [Moment.before_iff,Moment.through_iff] at later visible ⊢
    omega
  · cases s <;> rfl
  · obtain ⟨_,_,_,_,g,p,lg,lp⟩ := h.2
    cases s with
    | seller =>
      exact afterGoods h (Nat.le_antisymm lg (Nat.le_trans lo (Nat.le_of_eq ((received_iff ..).mpr g)))) n
    | buyer =>
      exact afterCash h (Nat.le_antisymm lp (Nat.le_trans lo (Nat.le_of_eq ((received_iff ..).mpr p)))) n

section Uniform
open ExchangeTime.Ratio (cancelScale)




def Flat (a : Table) (k : Nat) := ∀ p ∈ a.prices, p = k

theorem flatCost (ps : List Nat) (k : Nat) (flat : ∀ p ∈ ps, p = k)
    (n : Nat) (le : n ≤ ps.length) : cost ps n = n*k := by
  induction ps generalizing n with
  | nil => simp at le; simp [le,cost]
  | cons p ps ih =>
    obtain ⟨rfl,f⟩ := List.forall_mem_cons.mp flat
    cases n with
    | zero => simp [cost]
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at le
      rw [cost,ih f n le,Nat.succ_mul,Nat.add_comm]

variable {k : Nat}

theorem flatFace (h : Facts a xs t z) (f : Flat a k) :
    a.face = a.qty*k ∧ ∀ n, Package.dueFor a.book n = n*k*Package.scale a.book := by
  have eq : a.face = a.qty*k := by
    rw [← h.1.2.2.2.2.1,← h.1.2.2.2.1,← flatCost _ k f _ (Nat.le_refl _),
      (cut _ _).1,List.take_length]
  refine ⟨eq,fun n => ?_⟩
  change n*a.face = n*k*a.qty
  rw [eq,Nat.mul_comm a.qty,Nat.mul_assoc]

theorem flatValues (h : Facts a xs t z) (f : Flat a k) :
    let y := account a z
    let p := Package.sums a.book z
    p.acceptedPrice.exact 1 = some y.acceptedPrice ∧
    p.unpaidAccepted.exact 1 = some y.payment.openAmount ∧
    p.missingPrice.exact 1 = some (min (a.face-z.paid) y.missingPrice) ∧
    ∀ n, n ≤ y.covered ↔ n * Package.countBy a.book ≤ Package.bought a.book z.paid := by
  obtain ⟨_,amt,debt,capNow⟩ := (Package.value_iff h.2 _).mp rfl
  have pos := (Package.denominators h.2).1
  have val := (flatFace h f).2 z.taken
  rw [← flatCost _ k f z.taken (sizes h).1] at val
  refine ⟨?_,?_,?_,?_⟩
  · rw [amt,Scale.exact_iff,Nat.one_mul,val]
    exact ⟨pos,rfl⟩
  · rw [debt,Scale.exact_iff,Nat.one_mul,val,← Nat.mul_sub_right_distrib]
    exact ⟨pos,rfl⟩
  · rw [capNow,Scale.exact_iff,Nat.one_mul,Package.unearned,Package.balance,val,
      ← Nat.mul_sub_right_distrib,Package.productMin,Nat.min_comm]
    exact ⟨pos,rfl⟩
  · intro n
    have lower : n * Package.countBy a.book ≤ Package.bought a.book z.paid →
        n ≤ a.prices.length := by
      rw [h.1.2.2.2.1]
      exact fun g => (cancelScale _ _ _ (Package.denominators h.2).2).mp
        (Nat.le_trans g (Package.bounded h.2).2.2)
    change n ≤ bought a.prices z.paid ↔ _
    rw [bought_iff]
    have rhs : n * Package.countBy a.book ≤ Package.bought a.book z.paid ↔ n*k ≤ z.paid := by
      change n*a.face ≤ z.paid*a.qty ↔ _
      rw [(flatFace h f).1,Nat.mul_comm a.qty,← Nat.mul_assoc n k]
      exact cancelScale _ _ _ pos
    constructor
    · rintro ⟨le,u⟩
      rw [flatCost _ _ f n le] at u
      exact rhs.mpr u
    · intro u
      exact ⟨lower u,by rw [flatCost _ _ f n (lower u)]; exact rhs.mp u⟩

theorem flatCourt (h : Facts a xs t z) (f : Flat a k) (n : Nat) :
    (court a xs t {} (priceClaim a.order n) = some .pass ↔
      Package.court .accepted a.book {} xs t {} (priceClaim a.order n) = some .pass) ∧
    (court a xs t {} (goodsClaim a.order n) = some .pass ↔
      Package.court .accepted a.book {} xs t {} (goodsClaim a.order n) = some .pass) := by
  have d := h.1.2.2.1
  have val := (flatFace h f).2 z.taken
  rw [← flatCost _ k f z.taken (sizes h).1] at val
  constructor
  · rw [seller h,Table.order,Package.seller _ _ _ _ _ h.2 d,val,cancelScale _ _ _ (Package.denominators h.2).1,
      (cut _ _).1]
  · rw [buyer h,Table.order,Package.buyer _ _ _ _ _ h.2 d,← (flatValues h f).2.2.2]
    change _ ↔ _ ∧ _ ∧ z.taken+n ≤ bought _ _
    rw [bought_iff,h.1.2.2.2.1,(cut _ _).1]


def Bound.project (d : Nat) : Bound → Package.Range
  | .openUpTo _ => .unstated
  | .fixed n => .fixed ⟨n*d,d⟩
  | .deferred n => .deferred n

theorem flatLimits (h : Facts a xs t z) (f : Flat a k) (s : a.order.sequence ≠ .advance)
    (v : Reading) (r : Remedy) :
    ((report a z t v).bound r).project (Package.scale a.book) =
      Package.available a.book z t v r := by
  have defn : (report a z t v).bound r = limit (basis a z t) v r (cap a.order.rules r) := by
    cases r <;> rfl
  have bill : Package.unearned a.book z =
      (a.face-cost a.prices z.taken)*Package.scale a.book := by
    rw [Package.unearned,(flatFace h f).2,flatCost _ _ f _ (sizes h).1,Nat.mul_sub_right_distrib]
    rfl
  have div : divisible a.order = true := h.1.2.2.1
  have seq : a.book.sequence ≠ .advance := s
  have order : Package.details a.book = a.order := rfl
  have size : Package.size a.book = a.qty := rfl
  have price : Package.price a.book = a.face := rfl
  have law : a.book.rules = a.order.rules := rfl
  rw [defn]
  simp [Package.available,order,div,seq,size,price,basis,s,timing]
  cases mature a.order z t with
  | false => simp [limit,Bound.project]
  | true =>
    by_cases full : z.taken = a.qty
    · simp [full,limit,Bound.project]
    simp [full,limit,Package.ceilingAt,law,Package.balance,price]
    generalize cap a.order.rules r = l
    cases ag : l.agreed with
    | some n =>
      simp [ag,Option.orElse,Package.enlarged,Package.productMin,Bound.project]
      simp [ceiling,ag]
    | none =>
      have zero : min (a.face-z.paid) (l.mandatory.getD (a.face-z.paid)) = 0 ↔
          l.mandatory = some 0 ∨ a.face-z.paid = 0 := by
        cases b : l.mandatory <;> simp [b] <;> omega
      cases v <;> cases r <;>
        simp [ag,Package.usual,Option.orElse,bill,Package.balance,price,
          Package.enlarged,Package.productMin,Bound.project,zero] <;>
        by_cases ez : l.mandatory = some 0 ∨ a.face-z.paid = 0 <;> simp [ez,Bound.project]

end Uniform
end Dogma.Exchange.Batch.TierPrice
