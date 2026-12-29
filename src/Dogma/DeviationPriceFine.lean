import Dogma.DeviationPriceLedger
import Dogma.ForfeitFile





set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice
open DeviationBasis

structure Assessment where
  key : Key
  title : Forfeit.Title
  facts : Redress.Fault.File
  assessed : Moment

def missed (x : Assessment) := x.facts.breach.event

def dayLine (h : Story) (x : Assessment) : Forfeit.Day :=
  ⟨x.facts,h.order.cash.units,true⟩

def ledger (h : Story) (x : Assessment) : Forfeit.History :=
  ⟨x.title,(missed x).day,x.assessed,.business,.text,fun _ => dayLine h x⟩

def liability (h : Story) (x : Assessment) :=
  Forfeit.status .business .text x.title (dayLine h x) x.assessed

def period (h : Story) (x : Assessment) :=
  h.full && x.title.cause == .delay && x.facts.breach.debt == h.order.lot &&
  x.key != h.order.lot.key && x.key != h.order.cash.key &&
  (missed x).day == h.order.due.day + 1 && (missed x).earlier x.assessed &&
  x.assessed.through h.cut && volume h.order.lot (missed x) h.xs == 0

def Missed (h : Story) (x : Assessment) :=
  h.full = true ∧ x.title.cause = .delay ∧ x.facts.breach.debt = h.order.lot ∧
  x.key ≠ h.order.lot.key ∧ x.key ≠ h.order.cash.key ∧
  (missed x).day = h.order.due.day + 1 ∧ (missed x).earlier x.assessed = true ∧
  x.assessed.through h.cut = true ∧ Received h.order.lot (missed x) h.xs 0

theorem period_iff (h x) : period h x = true ↔ Missed h x := by
  simp [period,Missed,← received_iff,and_assoc]



def stillLiable (h : Story) (x : Assessment) :=
  Redress.Fault.liable (Redress.Fault.resolve .business .text x.facts h.cut)

def assess (h : Story) (x : Assessment) : Option Bond := do
  if !((period h x && liability h x == .yes) && stillLiable h x == .yes) then none else
  let raw ← Forfeit.bill (ledger h x) (fun _ => true) 1
  if raw % 10000 = 0 ∧ 0 < raw then
    some (Forfeit.debt x.title x.key (raw / 10000))
  else none



def Assessed (h : Story) (x : Assessment) (b : Bond) :=
  Missed h x ∧ Forfeit.Covered x.title (dayLine h x) x.assessed ∧
  Redress.Fault.liable (Redress.Fault.resolve .business .text x.facts x.assessed) = .yes ∧
  stillLiable h x = .yes ∧
  ∃ fee, 0 < fee ∧ x.title.chosen.tariff.scaledAt h.order.cash.units = 10000 * fee ∧
    b = Forfeit.debt x.title x.key fee

theorem bill (h x) (p : Missed h x) (w : liability h x = .yes) :
    Forfeit.bill (ledger h x) (fun _ => true) 1 =
      some (x.title.chosen.tariff.scaledAt h.order.cash.units) := by
  have t : (missed x).through x.assessed = true := by
    simp [Moment.through,p.2.2.2.2.2.2.1]
  have ok : Forfeit.good (ledger h x) (fun _ => true) 1 = true := by
    change (true && ((missed x).day == (missed x).day && (missed x).through x.assessed &&
      (liability h x).allows true)) = true
    simp [t,w,Evidence.allows]
  rw [Forfeit.bill,if_pos ok]
  change some (x.title.chosen.tariff.scaledAt (0 + h.order.cash.units)) = _
  rw [Nat.zero_add]

theorem assess_iff (h x b) : assess h x = some b ↔ Assessed h x b := by
  have eligible : liability h x = .yes ↔
      Forfeit.Covered x.title (dayLine h x) x.assessed ∧
      Redress.Fault.liable (Redress.Fault.resolve .business .text x.facts x.assessed) = .yes :=
    Forfeit.right ..
  unfold Assessed
  unfold assess
  by_cases ok : (period h x = true ∧ liability h x = .yes) ∧ stillLiable h x = .yes
  · obtain ⟨⟨p,w⟩,cur⟩ := ok
    have facts := (period_iff ..).mp p
    obtain ⟨c,r⟩ := eligible.mp w
    simp only [p,w,cur,facts,c,r, beq_self_eq_true, Bool.and_self, Bool.not_true, if_false,
      true_and, bill h x facts w, bind, Option.bind]
    let raw := x.title.chosen.tariff.scaledAt h.order.cash.units
    split
    · next yes =>
      constructor
      · intro eq
        exact ⟨raw / 10000, by dsimp only [raw]; omega, by dsimp only [raw]; omega, (Option.some.inj eq).symm⟩
      · rintro ⟨fee,_,u,rfl⟩
        rw [show x.title.chosen.tariff.scaledAt h.order.cash.units / 10000 = fee by omega]
    · next no =>
      constructor
      · intro z; contradiction
      · rintro ⟨fee,pos,u,_⟩
        omega
  · have bad : ((period h x && liability h x == .yes) && stillLiable h x == .yes) = false := by
      simp [Bool.eq_false_iff,ok]
    rw [bad, Bool.not_false, if_pos rfl, eq_false (by simp : (none : Option Bond) ≠ some b), false_iff]
    rintro ⟨p,c,r,cur,_⟩
    exact ok ⟨⟨(period_iff ..).mpr p,eligible.mpr ⟨c,r⟩⟩,cur⟩



def postings (h : Story) (x : Assessment) (b : Bond) :=
  h.point.seen.all fun e =>
    e.what.forKey != b.key || (b.direct e && x.assessed.earlier e.time)

def Posted (h : Story) (x : Assessment) (b : Bond) :=
  ∀ e ∈ h.point.seen, e.what.forKey = b.key →
    Qualifies b e ∧ x.assessed.earlier e.time = true

theorem postings_iff (h x b) : postings h x b = true ↔ Posted h x b := by
  simp only [postings,Posted,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    direct_iff,bne_iff_ne]
  constructor
  · intro p e i k
    exact (p e i).resolve_left (fun no => no k)
  intro p e i
  by_cases k : e.what.forKey = b.key
  · exact .inr (p e i k)
  · exact .inl k



def fineCase (d : File) (h : Story) (x : Assessment) (s : Stay) (n : Nat) :=
  run d h.point fun v => do
    let b ← assess h x
    if clear h b s && Batch.supported h.order (primary b h.xs) h.cut &&
        postings h x b && decide (volume b h.cut h.xs ≤ b.units) then
      some (b, (balance b h.cut h.xs).openAmount, hearing d h v b s n)
    else none

def Settled (h : Story) (x : Assessment) (b : Bond) (r : Nat) :=
  Posted h x b ∧ ∃ paid, Received b h.cut h.xs paid ∧ paid + r = b.units

theorem settled_iff (h x b r) :
    postings h x b = true ∧ volume b h.cut h.xs ≤ b.units ∧
      (balance b h.cut h.xs).openAmount = r ↔ Settled h x b r := by
  simp [Settled,postings_iff,← received_iff,balance,settle]
  intro _
  omega

theorem fineCase_iff (d h x s n v b r a) :
    (v,some (b,r,a)) ∈ fineCase d h x s n ↔
    (h.point,v) ∈ d.versions ∧ Assessed h x b ∧ Common h b s ∧
      Batch.Compatible h.order (primary b h.xs) h.cut ∧
      Settled h x b r ∧ hearing d h v b s n = a := by
  simp only [fineCase,run_iff,bind,Option.bind_eq_some,← assess_iff,
    ← clear_iff,← Batch.supported_iff,← settled_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,k,eq⟩
    split at eq
    · next chk =>
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp id Prod.mk.inj
      simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at chk
      exact ⟨k,chk.1,chk.2.1,⟨chk.2.2.1,chk.2.2.2,rfl⟩,rfl⟩
    · contradiction
  · rintro ⟨k,c,u,⟨p,q,rfl⟩,rfl⟩
    exact ⟨b,k,by simp [c,u,p,q]⟩

theorem fineRight_iff (d h x s n v b r) :
    (v,some (b,r,some Batch.Answer.pass)) ∈ fineCase d h x s n ↔
    (h.point,v) ∈ d.versions ∧ Assessed h x b ∧ Settled h x b r ∧ Right d h v b s n := by
  rw [fineCase_iff,hearing_iff]
  constructor
  · rintro ⟨i,u,_,_,p,q⟩
    exact ⟨i,u,p,q⟩
  · rintro ⟨i,u,p,q⟩
    have saved := q
    obtain ⟨c,_,_,_,_,book,_⟩ := saved
    exact ⟨i,u,c,book,p,q⟩

theorem fineBounds (d h x s n v b r)
    (i : (v,some (b,r,some Batch.Answer.pass)) ∈ fineCase d h x s n) :
    volume b h.cut h.xs + r = b.units ∧ b.debtor = h.order.lot.debtor ∧
    b.creditor = h.order.lot.creditor ∧ b.source = h.order.lot.key ∧
    0 < n ∧ volume h.order.cash h.cut h.xs + n ≤ h.order.cash.units := by
  obtain ⟨_,⟨p,c,_,_,fee,_,_,rfl⟩,⟨_,paid,receipt,sum⟩,a⟩ := (fineRight_iff ..).mp i
  have id : x.title.obligation = h.order.lot := c.1.trans p.2.2.1
  rw [(received_iff ..).mpr receipt]
  exact ⟨sum,by change x.title.obligation.debtor = _; rw [id],
    by change x.title.obligation.creditor = _; rw [id],congrArg Bond.key id,
    priceBound _ _ _ _ _ _ a⟩



theorem fineCured_iff (d h x s n v b r g o) (a : Common h b s)
    (why : Based d h.point v (court .seller) g)
    (ord : InForce d h v (request h s n) o)
    (book : Batch.Compatible h.order (primary b h.xs) h.cut)
    (due : h.order.due.earlier h.cut = true)
    (full : Received h.order.lot h.cut h.xs h.order.lot.units)
    (initial : Initially h b s o) :
    (v,some (b,r,some Batch.Answer.pass)) ∈ fineCase d h x s n ↔
      (h.point,v) ∈ d.versions ∧ Assessed h x b ∧ Posted h x b ∧
      volume b h.cut h.xs + r = b.units ∧
      0 < n ∧ volume h.order.cash h.cut h.xs + n ≤ h.order.cash.units := by
  rw [fineRight_iff, cured_iff d h v b s n g o a why ord book due full initial]
  simp [Settled,← received_iff,and_assoc]



theorem duplicate (d) (h : Story) (x s n v b r a) (e f : Item Delivery)
    (i : e ∈ h.point.seen) (j : f ∈ h.point.seen) (same : e.uid = f.uid) (diff : e ≠ f) :
    (v,some (b,r,a)) ∉ fineCase d h x s n := by
  intro found
  obtain ⟨_,_,c,_⟩ := (fineCase_iff ..).mp found
  exact diff (Trace.unique_id c.2.2.2.2.2.1 i j same)

end Dogma.Exchange.DeviationPrice
