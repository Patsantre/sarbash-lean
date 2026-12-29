import Dogma.ExchangeRatioJournal
import Dogma.BatchSeller




set_option autoImplicit false
namespace Dogma.ExchangeTime.Ratio
open Linked Linked.Quantity DefaultTime

inductive Reason where | waiting | overdue | threat
  deriving Repr, DecidableEq


inductive Cap where
  | barred
  | outside
  | whole (amount : Nat)
  | part (amount : Scale)
  deriving Repr, DecidableEq

def Cap.allows (c : Cap) (n : Nat) : Option Bool :=
  match c with
  | .barred => some false
  | .outside => none
  | .whole q => some (decide (0 < n ∧ n = q))
  | .part s => some (fits s n)

theorem guard_iff (b : Bool) (c : Cap) (n : Nat) :
    (if b then c else Cap.barred).allows n = some true ↔ b = true ∧ c.allows n = some true := by
  cases b <;> simp [Cap.allows]

def natural (split : Bool) (q : Nat) : Cap :=
  if split then .part ⟨q,1⟩ else .whole q

theorem natural_iff (b q n) : (natural b q).allows n = some true ↔
    0 < n ∧ n ≤ q ∧ (b = true ∨ n = q) := by
  cases b <;> simp [natural,Cap.allows,fits] <;> omega

structure Value where
  bought : Scale
  acceptedPrice : Scale
  unpaidAccepted : Scale
  missingPrice : Scale
  deriving Repr, DecidableEq

structure Report where
  state : Input.State
  period : Option Timing.Window
  offer : Option (Bool × Bool)
  losses : Bool
  value : Option Value
  defer : Cap
  past : Cap
  risk : Cap
  deriving Repr, DecidableEq



def Report.cap (r : Report) (why : Reason) (w : Way) : Cap :=
  match why,w with
  | .waiting,.stop => r.defer
  | .waiting,.decline => .barred
  | .overdue,_ => r.past
  | .threat,_ => r.risk

namespace Input

def separable (b : Instalments.Policy) := b.separable && !b.together

def both (i : Input) := separable i.money && separable i.goods

def measured (i : Input) := i.both && i.x.matched && valid i.terms i.p i.q

def Measured (i : Input) :=
  i.money.separable = true ∧ i.money.together = false ∧
  i.goods.separable = true ∧ i.goods.together = false ∧
  i.x.matched = true ∧ Allocation i.terms i.p i.q

theorem measured_iff (i : Input) : i.measured = true ↔ i.Measured := by
  simp [measured,Measured,both,separable,valid_iff,and_assoc]

def enabled (i : Input) :=
  joined i.x && openDebt i.x.advance && i.x.reciprocal && i.x.change != .excluded &&
    (i.defence == .absent || !prevents i.x.advance)

def Enabled (i : Input) :=
  Connected i.x ∧ Open i.x.advance ∧ i.x.reciprocal = true ∧ i.x.change ≠ .excluded ∧
  (i.defence = .absent ∨ ¬(Mora i.x.advance ∧ i.x.advance.noOtherWay = true))

theorem enabled_iff (i : Input) : i.enabled = true ↔ i.Enabled := by
  simp [enabled,Enabled,joined_iff,open_iff,prevents,← creditor_iff,not_and,and_assoc]
  cases h : creditorLate i.x.advance <;> simp [h]



def valuation (i : Input) (s : State) : Option Value :=
  let v := i.terms
  let m := s.sums.paid
  let k := s.sums.taken
  if i.measured then some
    ⟨⟨weight v i.p i.q m, den v i.p⟩,⟨weight v.back i.q i.p k,den v.back i.q⟩,
     band v.back i.q i.p k 0 m,band v.back i.q i.p i.q k m⟩
  else none

theorem paidFor (i : Input) (s : State) (v : Value) (g : i.valuation s = some v) :
    i.Measured ∧
    (s.sums.taken * v.bought.denominator ≤ v.bought.numerator ↔
      v.acceptedPrice.numerator ≤ s.sums.paid * v.acceptedPrice.denominator) ∧
    (v.unpaidAccepted.numerator = 0 ↔ s.sums.taken * v.bought.denominator ≤ v.bought.numerator) := by
  simp only [valuation] at g
  split at g
  · rename_i ok
    cases g
    have a := (measured_iff ..).mp ok
    have eq := inverse _ _ _ s.sums.paid s.sums.taken a.2.2.2.2.2
    refine ⟨a,eq,?_⟩
    simp only [band,fromZero,Nat.zero_max,Nat.sub_eq_zero_iff_le]
    exact eq.symm
  · contradiction

theorem moneyBalance (i : Input) (s : State) (a : i.read = some s)
    (v : Value) (g : i.valuation s = some v) :
    0 < v.acceptedPrice.denominator ∧
    v.unpaidAccepted.numerator + v.missingPrice.numerator =
      (i.p-s.sums.paid)*v.acceptedPrice.denominator ∧
    v.unpaidAccepted.denominator = v.acceptedPrice.denominator ∧
    v.missingPrice.denominator = v.acceptedPrice.denominator := by
  have k := ((read_iff ..).mp a).2.2.2.2.2
  simp only [valuation] at g
  split at g
  · rename_i ok
    cases g
    have f := (reverse_iff ..).mpr ((measured_iff ..).mp ok).2.2.2.2.2
    refine ⟨positive _ _ _ f,?_,rfl,rfl⟩
    have eq := splitBound i.terms.back i.q i.p s.sums.taken 0 s.sums.paid k
    simp only [Nat.max_zero] at eq
    rw [eq]
    simp [band,fromZero,face _ _ _ f,Nat.mul_sub_right_distrib]
  · contradiction

def amount (i : Input) (d m k : Nat) :=
  if i.measured then Cap.part (band i.terms i.p i.q d m k)
  else if m = 0 ∧ k = 0 ∧ d = i.p then natural i.both i.q
  else Cap.outside

def Extent (i : Input) (d m k n : Nat) :=
  (i.Measured ∧ 0 < n ∧
    weight i.terms i.p i.q m + n*den i.terms i.p ≤ weight i.terms i.p i.q d ∧
    (k+n)*den i.terms i.p ≤ weight i.terms i.p i.q d) ∨
  (m = 0 ∧ k = 0 ∧ d = i.p ∧ 0 < n ∧ n ≤ i.q ∧ (i.both = true ∨ n = i.q))

theorem amount_iff (i : Input) (d m k n : Nat) :
    (i.amount d m k).allows n = some true ↔ i.Extent d m k n := by
  cases h : i.measured
  · simp only [amount,h,Bool.false_eq_true,if_false,Extent,← measured_iff,false_and,false_or]
    split
    · rename_i c
      simp [natural_iff,c.1,c.2.1,c.2.2]
    · rename_i c
      simp [Cap.allows,← and_assoc]
      omega
  · have g := (measured_iff ..).mp h
    have f := g.2.2.2.2.2
    simp only [amount,h,if_true,Cap.allows,Option.some.injEq,band_iff _ _ _ _ _ _ _ f,
      Extent,g,true_and]
    refine ⟨Or.inl,?_⟩
    rintro (a|⟨rfl,rfl,rfl,pos,le,_⟩)
    · exact a
    · have mul := Nat.mul_le_mul_right (den i.terms i.p) le
      simp [face _ _ _ f,fromZero,pos,mul]

def deferFor (i : Input) (s : State) :=
  if i.enabled && i.x.change == .waitUntilFull then
    natural (separable i.goods) (i.q - s.sums.taken)
  else .barred

def overdueFor (i : Input) (s : State) :=
  if i.enabled && decide (s.sums.paid < s.matured) then
    i.amount s.matured s.sums.paid s.sums.taken
  else .barred



def threatFor (i : Input) (s : State) :=
  if i.enabled && i.x.obvious && i.days != [] && decide (s.matured < i.p) then
    i.amount i.p (max s.matured s.sums.paid) s.sums.taken
  else .barred

def report (i : Input) (h : Step → Consequence) (s : State) : Report :=
  ⟨s,(scheduled i.f i.now).bind id,response i.f i.e i.sites i.reply,
   i.losses h,i.valuation s,i.deferFor s,i.overdueFor s,i.threatFor s⟩

def evaluate (i : Input) (h : Step → Consequence) := i.read.map (i.report h)

def ask (i : Input) (h : Step → Consequence) (why : Reason) (w : Way) (n : Nat) :=
  (i.evaluate h).bind fun r => (r.cap why w).allows n

theorem evaluate_iff (i h r) : evaluate i h = some r ↔
    i.Facts r.state ∧ scheduled i.f i.now = some r.period ∧
    response i.f i.e i.sites i.reply = r.offer ∧ i.losses h = r.losses ∧
    i.valuation r.state = r.value ∧ i.deferFor r.state = r.defer ∧
    i.overdueFor r.state = r.past ∧ i.threatFor r.state = r.risk := by
  cases a : i.read with
  | none => simp [evaluate,← read_iff,a]
  | some s =>
    have v := ((read_iff ..).mp a).1.1
    simp only [admissibleAt,Bool.and_eq_true] at v
    have perm : permitted i.f i.now = true := v.1.1.1.1
    cases r
    simp only [evaluate,a,Option.map,Option.some.injEq,report,Report.mk.injEq,
      ← read_iff,scheduled,perm,if_true,Option.bind]
    constructor <;> rintro ⟨rfl,u⟩ <;> exact ⟨rfl,u⟩

def Permitted (i : Input) (s : State) (why : Reason) (w : Way) (n : Nat) :=
  i.Enabled ∧
  match why with
  | .waiting => i.x.change = .waitUntilFull ∧ w = .stop ∧
      0 < n ∧ s.sums.taken + n ≤ i.q ∧ (separable i.goods = true ∨ s.sums.taken + n = i.q)
  | .overdue => s.sums.paid < s.matured ∧ i.Extent s.matured s.sums.paid s.sums.taken n
  | .threat => i.x.obvious = true ∧ (∃ day, Origin i.clock i.x day) ∧ s.matured < i.p ∧
      i.Extent i.p (max s.matured s.sums.paid) s.sums.taken n

theorem report_iff (i : Input) (h s why w n) :
    ((i.report h s).cap why w).allows n = some true ↔ i.Permitted s why w n := by
  cases why with
  | waiting =>
    cases w with
    | decline => simp [report,Report.cap,Cap.allows,Permitted]
    | stop =>
      simp only [report,Report.cap,deferFor,guard_iff,Bool.and_eq_true,enabled_iff,beq_iff_eq,
        natural_iff,Permitted,and_assoc,true_and]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      cases separable i.goods <;> simp <;> omega
  | overdue =>
    simp only [report,Report.cap,overdueFor,guard_iff,Bool.and_eq_true,enabled_iff,
      decide_eq_true_eq,amount_iff,Permitted,and_assoc]
  | threat =>
    simp only [report,Report.cap,threatFor,guard_iff,Bool.and_eq_true,enabled_iff,
      bne_iff_ne,days_iff,decide_eq_true_eq,amount_iff,Permitted,and_assoc]

theorem ask_iff (i h why w n) :
    ask i h why w n = some true ↔ ∃ s, i.Facts s ∧ i.Permitted s why w n := by
  simp only [ask,evaluate,← read_iff]
  cases i.read <;> simp [report_iff]

theorem within (i : Input) (h why w n) (a : i.ask h why w n = some true) :
    0 < n ∧ volume i.lot i.now i.history + n ≤ i.q ∧
      volume i.price i.now i.history < i.p := by
  obtain ⟨s,g,c⟩ := (ask_iff ..).mp a
  have r := (read_iff ..).mpr g
  obtain ⟨_,m,k,_⟩ := g
  rw [(received_iff ..).mpr m,(received_iff ..).mpr k]
  obtain ⟨_,⟨_,y,yh,yl⟩,_⟩ := c.1
  have paid : received i.x = y := (received_iff ..).mpr yh
  rw [← (matchedSums _ _ r).1,paid]
  have t (d x) (hd : d ≤ i.p) (u : i.Extent d x s.sums.taken n) :
      0 < n ∧ s.sums.taken+n ≤ i.q := by
    rcases u with ⟨j,p,_,z⟩|⟨_,e,_,p,l,_⟩
    · have b := j.2.2.2.2.2
      have bnd := monotone i.terms i.p i.q d i.p hd
      rw [face _ _ _ b] at bnd
      exact ⟨p,Nat.le_of_not_gt (fun o => Nat.not_lt_of_ge (Nat.le_trans z bnd)
        (Nat.mul_lt_mul_of_pos_right o (positive _ _ _ b)))⟩
    · exact ⟨p,by omega⟩
  have result : 0 < n ∧ s.sums.taken+n ≤ i.q := by
    cases why with
    | waiting => exact ⟨c.2.2.2.1,c.2.2.2.2.1⟩
    | overdue => exact t _ _ (bound _ _ r) c.2.2
    | threat => exact t _ _ (Nat.le_refl _) c.2.2.2.2
  exact ⟨result.1,result.2,yl⟩

theorem known_iff (i : Input) (s h why w n) (a : i.read = some s) :
    i.ask h why w n = some true ↔ i.Permitted s why w n := by
  simp [ask_iff,← read_iff,a]

theorem waiting_iff (i : Input) (s h w n) (a : i.read = some s) :
    i.ask h .waiting w n = some true ↔
      i.Enabled ∧ i.x.change = .waitUntilFull ∧ w = .stop ∧
      0 < n ∧ s.sums.taken+n ≤ i.q ∧ (separable i.goods = true ∨ s.sums.taken+n = i.q) :=
  known_iff _ _ _ _ _ _ a

theorem extent_iff (i : Input) (d m k n) (g : i.Measured) :
    i.Extent d m k n ↔ fits (band i.terms i.p i.q d m k) n = true := by
  rw [← amount_iff]
  simp only [amount,(measured_iff ..).mpr g,if_true,Cap.allows,Option.some.injEq]

theorem overdue_iff (i : Input) (s h w n) (a : i.read = some s) (g : i.Measured) :
    i.ask h .overdue w n = some true ↔ i.Enabled ∧ s.sums.paid < s.matured ∧ 0 < n ∧
      weight i.terms i.p i.q s.sums.paid + n*den i.terms i.p ≤ weight i.terms i.p i.q s.matured ∧
      (s.sums.taken+n)*den i.terms i.p ≤ weight i.terms i.p i.q s.matured := by
  rw [known_iff _ _ _ _ _ _ a]
  simp only [Permitted,extent_iff _ _ _ _ _ g,band_iff _ _ _ _ _ _ _ g.2.2.2.2.2]

theorem threat_iff (i : Input) (s h w n) (a : i.read = some s) (g : i.Measured) :
    i.ask h .threat w n = some true ↔
      i.Enabled ∧ i.x.obvious = true ∧ (∃ day, Origin i.clock i.x day) ∧ s.matured < i.p ∧
      0 < n ∧ weight i.terms i.p i.q (max s.matured s.sums.paid) + n*den i.terms i.p ≤
      i.q*den i.terms i.p ∧ s.sums.taken+n ≤ i.q := by
  rw [known_iff _ _ _ _ _ _ a]
  simp only [Permitted,extent_iff _ _ _ _ _ g,full_iff _ _ _ _ _ _ g.2.2.2.2.2]



theorem unpriced (i : Input) (s h w n) (a : i.read = some s)
    (partialCash : 0 < s.sums.paid) (bad : ¬i.Measured) :
    i.ask h .overdue w n ≠ some true ∧ i.ask h .threat w n ≠ some true := by
  have no (d m : Nat) (pos : 0 < m) : ¬i.Extent d m s.sums.taken n := by
    rintro (⟨k,_⟩|⟨k,_⟩)
    · exact bad k
    · omega
  constructor
  · intro p
    exact no _ _ partialCash ((known_iff _ _ _ _ _ _ a).mp p).2.2
  · intro p
    exact no _ _ (Nat.lt_of_lt_of_le partialCash (Nat.le_max_right ..))
      ((known_iff _ _ _ _ _ _ a).mp p).2.2.2.2

theorem noPastLoss (i : Input) (s h) (a : i.read = some s) (z : s.matured = 0) :
    i.losses h = false := by
  rw [← Bool.not_eq_true,losses_iff]
  rintro ⟨b,member,_,_,t,short,_⟩
  have u := ((read_iff ..).mp a).2.2.2.1.2 b member t
  omega

theorem fullPayment (i : Input) (s h why w n) (a : i.read = some s)
    (paid : s.sums.paid = i.p) : i.ask h why w n = some false := by
  have eq := (matchedSums _ _ a).1.trans paid
  have o : openDebt i.x.advance = false := by
    have same : volume i.x.advance.claim i.x.advance.cut i.x.advance.paid =
        i.x.advance.claim.units := eq
    simp [openDebt,same]
  have e : i.enabled = false := by simp [enabled,o]
  cases why <;> cases w <;>
    simp [ask,evaluate,a,report,Report.cap,deferFor,overdueFor,threatFor,e,Cap.allows]

theorem finalUniform (i : Input) (s h w n) (a : i.read = some s) (g : i.Measured)
    (lin : i.terms = .uniform) (d : s.matured = i.p) :
    i.ask h .overdue w n = some true ↔
      i.Enabled ∧ 0 < n ∧ n*i.p ≤ (i.p-s.sums.paid)*i.q ∧ s.sums.taken+n ≤ i.q := by
  obtain ⟨_,_,_,p,q⟩ := matchedSums _ _ a
  rw [known_iff _ _ _ _ _ _ a]
  simp only [Permitted,d,extent_iff _ _ _ _ _ g,lin,uniform_iff _ _ _ _ _ p q]
  constructor
  · exact fun z => ⟨z.1,z.2.2⟩
  · rintro ⟨e,t⟩
    have pos := Nat.mul_pos t.1 p
    refine ⟨e,?_,t⟩
    apply Nat.lt_of_not_ge
    intro k
    have b := t.2.1
    rw [Nat.sub_eq_zero_of_le k,Nat.zero_mul] at b
    omega



theorem sameView (i : Input) (h w n r z) (one : i.earlier = [])
    (a : i.evaluate (fun _ => h) = some r)
    (old : compareAt i.clock i.f i.e i.sites i.reply .with328 i.defence w n h = some z) :
    r.period = z.period ∧ r.offer = z.offer ∧ r.losses = z.losses := by
  obtain ⟨_,u,b,l,_⟩ := (evaluate_iff ..).mp a
  obtain ⟨_,u',b',_,l'⟩ := (sameRecord ..).mp old
  rw [singleLoss _ _ one] at l
  exact ⟨Option.some.inj (u.symm.trans u'),b.symm.trans b',l.symm.trans l'⟩

theorem oldUnit (i : Input) (s h w n z) (a : i.read = some s) (g : i.Measured)
    (lin : i.terms = .uniform) (d : s.matured = i.p) (unit : i.p = i.q)
    (ord : i.x.change = .ordinary)
    (old : compareAt i.clock i.f i.e i.sites i.reply .with328 i.defence w n h = some z) :
    i.ask (fun _ => h) .overdue w n = some true ↔ z.available = true := by
  have k := (sameRecord ..).mp old
  have last := (expired i.clock i.x).mpr ((fullDate _ _ a).mp d)
  have dueNow := (due_iff ..).mp last
  obtain ⟨pay,rest,_,pos,_⟩ := matchedSums _ _ a
  have simple := cancelScale n (i.p-s.sums.paid) i.p pos
  let y := substituteDate i.clock i.x
  have pre : Precondition .independent y ↔ Connected i.x ∧ Open i.x.advance := by
    simp only [Precondition,y,dueNow,true_or,and_true]
    rfl
  have allowed : (Full .with328 y w ∧ n ≤ y.principal.units) ∨ InPart .with328 y n ↔
      i.x.reciprocal = true ∧ n + s.sums.paid ≤ i.q := by
    change (Full .with328 i.x w ∧ n ≤ i.q) ∨ InPart .with328 i.x n ↔ _
    have u : i.x.principal.units = i.x.advance.claim.units := unit.symm
    have zq : i.x.principal.units = i.q := rfl
    simp only [Full,InPart,ord,pay,g.2.2.2.2.1,u,zq]
    have up : i.x.advance.claim.units = i.q := unit
    cases i.x.reciprocal <;> simp [up] <;> omega
  rw [finalUniform _ _ _ _ _ a g lin d,← k.2.2.2.1,Bool.and_eq_true,choose_iff,may_iff]
  change _ ↔ ((Precondition .independent y ∧ 0 < n ∧ i.x.change ≠ .excluded ∧
      ((Full .with328 y w ∧ n ≤ y.principal.units) ∨ InPart .with328 y n)) ∧
    (i.defence = .absent ∨ ¬(Mora i.x.advance ∧ i.x.advance.noOtherWay = true))) ∧
    decide (n ≤ remains i.f i.e) = true
  rw [pre,allowed,rest,decide_eq_true_eq,← unit,simple]
  unfold Enabled
  constructor
  · rintro ⟨⟨c,o,r,u,b⟩,p,v,t⟩
    exact ⟨⟨⟨⟨c,o⟩,p,u,r,by omega⟩,b⟩,by omega⟩
  · rintro ⟨⟨⟨⟨c,o⟩,p,u,r,v⟩,b⟩,t⟩
    exact ⟨⟨c,o,r,u,b⟩,p,by omega,by omega⟩

end Input

open Dogma.Exchange.Batch



theorem multiple (o : Order) (xs t z) (a : totals o xs t = some z)
    (pre : o.sequence = .advance) (div : divisible o = true) (d : o.due.earlier t = true)
    (normal : o.rules = {}) (wait : o.awaitWhole = false)
    (exactPaid : z.paid/o.unitPrice*o.unitPrice = z.paid) :
    let n := min (o.lot.units-z.taken) (o.lot.units-z.paid/o.unitPrice)
    supplyLimit o z t = some n ∧ exitLimit o z t = some n ∧
    (band .uniform o.cash.units o.lot.units o.cash.units z.paid z.taken).exact 1 = some n ∧
    (Scale.mk o.cash.units o.lot.units).exact z.taken = some (acceptedValue o z) := by
  intro n
  obtain ⟨⟨⟨_,rate,q,_,_,facePrice⟩,_⟩,_⟩ := (totals_iff ..).mp a
  have pos : 0 < o.cash.units := facePrice.symm ▸ Nat.mul_pos q rate
  have full : z.paid = o.cash.units → n = 0 := by
    intro e
    have k : z.paid / o.unitPrice = o.lot.units :=
      Nat.eq_of_mul_eq_mul_right rate (exactPaid.trans (e.trans facePrice))
    simp [n,k]
  refine ⟨(supply_iff ..).mpr ⟨pre,div,d,.inl wait,exactPaid,?_⟩,
    (exit_iff ..).mpr ⟨pre,div,d,.inl wait,exactPaid,?_⟩,?_,?_⟩
  · split
    · exact (full (by assumption)).symm
    · simp [n,normal,Dogma.Exchange.ceiling]
  · split
    · exact (full (by assumption)).symm
    · simp [n,normal,Dogma.Exchange.ceiling]
  · rw [integral_iff _ _ _ _ _ _ _ ⟨pos,q,trivial⟩]
    have eq : z.paid * o.lot.units = (z.paid/o.unitPrice)*o.cash.units := by
      rw [facePrice,Nat.mul_comm o.lot.units o.unitPrice,← Nat.mul_assoc,exactPaid]
    have big : max (z.paid/o.unitPrice*o.cash.units) (z.taken*o.cash.units) =
        (max (z.paid/o.unitPrice) z.taken)*o.cash.units := by
      rcases Nat.le_total (z.paid/o.unitPrice) z.taken with l|l
      · rw [Nat.max_eq_right l,Nat.max_eq_right (Nat.mul_le_mul_right _ l)]
      · rw [Nat.max_eq_left l,Nat.max_eq_left (Nat.mul_le_mul_right _ l)]
    simp only [den,weight,eq,Nat.mul_comm o.cash.units o.lot.units,big,
      ← Nat.mul_sub_right_distrib]
    apply congrArg (· * o.cash.units)
    dsimp [n]
    omega
  · rw [Scale.exact_iff]
    refine ⟨q,?_⟩
    simp only [acceptedValue,facePrice,Nat.mul_assoc,Nat.mul_comm o.unitPrice o.lot.units]


theorem sameBatch (i : Input) (s : Input.State) (o : Order) (z : Totals)
    (read : i.read = some s) (cash : o.cash = i.price) (goods : o.lot = i.lot)
    (a : totals o i.history i.now = some z) : z = s.sums := by
  obtain ⟨_,m,k,_⟩ := (Input.read_iff ..).mp read
  obtain ⟨_,u,v⟩ := (totals_iff ..).mp a
  rw [goods] at u
  rw [cash] at v
  simp only [← received_iff] at u v m k
  have l := u.symm.trans k
  have r := v.symm.trans m
  cases z
  cases s with
  | mk sums d => cases sums; simp_all



theorem multipleOnJournal (i : Input) (s : Input.State) (o : Order) (z : Totals)
    (read : i.read = some s) (g : i.Measured) (lin : i.terms = .uniform)
    (last : s.matured = i.p) (cash : o.cash = i.price) (goods : o.lot = i.lot)
    (a : totals o i.history i.now = some z)
    (pre : o.sequence = .advance) (div : divisible o = true) (d : o.due.earlier i.now = true)
    (normal : o.rules = {}) (wait : o.awaitWhole = false)
    (exactPaid : z.paid/o.unitPrice*o.unitPrice = z.paid) :
    ∃ cap, supplyLimit o z i.now = some cap ∧ exitLimit o z i.now = some cap ∧
      ∀ h w n, i.ask h .overdue w n = some true ↔ i.Enabled ∧ 0 < n ∧ n ≤ cap := by
  obtain ⟨u,v,e,_⟩ := multiple _ _ _ _ a pre div d normal wait exactPaid
  refine ⟨_,u,v,?_⟩
  intro h w n
  obtain ⟨_,_,_,p,q⟩ := Input.matchedSums _ _ read
  rw [Input.finalUniform _ _ _ _ _ read g lin last,← uniform_iff _ _ _ _ _ p q]
  have k := sameBatch _ _ _ _ read cash goods a
  rw [cash,goods,k] at e
  obtain ⟨_,eq⟩ := (Scale.exact_iff ..).mp e
  rw [Nat.one_mul] at eq
  rw [k]
  apply and_congr Iff.rfl
  rw [fits,decide_eq_true_eq]
  change 0 < n ∧ 0 < i.p ∧ n*i.p ≤ (band .uniform i.p i.q i.p s.sums.paid s.sums.taken).numerator ↔ _
  change _ * i.p = (band .uniform i.p i.q i.p s.sums.paid s.sums.taken).numerator at eq
  rw [← eq,cancelScale _ _ _ p,and_iff_right p,goods]

end Dogma.ExchangeTime.Ratio
