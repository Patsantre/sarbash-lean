import Dogma.LossFinding




set_option autoImplicit false
namespace Dogma.Plural.LossFinding
open ShareBack ShareBack.Fraction ShareBack.Fraction.Insolvent
open Rational (Outcome remains)

def unpaid (r : Request) : Ratio := ⟨face r - returned r * num r, num r⟩
def increase (r : Request) := Risk.extra (plain r) (failureOf r)
def whole (r : Request) := Risk.finalShare (plain r) (failureOf r)

structure Division where
  loss : Ratio
  increment : Ratio
  each : Ratio
  deriving Repr, DecidableEq

def divide (m : Reading) (r : Request) (s : Sources) :=
  if ready m r s then some (Division.mk (unpaid r) (increase r) (whole r)) else none

def burden (m : Reading) (r : Request) (s : Sources) (p : Person) :=
  if ready m r s then Risk.burden (plain r) (failureOf r) p else none

structure Distribution (r : Request) (z : Division) : Prop where
  originalCount : z.loss.count = num r
  missing : z.loss.total + returned r * num r = face r
  denominator : z.increment.count = num r * z.each.count
  spread : z.increment.total = z.loss.total
  remaining : z.each.count + 1 = num r
  conservation : z.each.total + returned r = face r

theorem numbers {m r s} (h : Grounds m r s) :
    Distribution r ⟨unpaid r,increase r,whole r⟩ :=
  ⟨rfl,Nat.sub_add_cancel (Nat.le_of_lt h.short),rfl,rfl,
   (Risk.survivors (good h)).1,(Risk.balance (good h)).2.2.2.2.2⟩

theorem equalRatio {a b : Ratio} (t : a.total = b.total) (n : a.count = b.count) :
    a = b := by
  cases a
  cases b
  exact (Ratio.mk.injEq ..).mpr ⟨t,n⟩

theorem determined {r z v} (a : Distribution r z) (b : Distribution r v) : z = v := by
  have t := Nat.add_right_cancel (a.missing.trans b.missing.symm)
  have n := Nat.add_right_cancel (a.remaining.trans b.remaining.symm)
  cases z
  cases v
  refine (Division.mk.injEq ..).mpr ⟨equalRatio t (a.originalCount.trans b.originalCount.symm),
    equalRatio (a.spread.trans (t.trans b.spread.symm)) ?_,
    equalRatio (Nat.add_right_cancel (a.conservation.trans b.conservation.symm)) n⟩
  exact a.denominator.trans ((congrArg (Nat.mul (num r)) n).trans b.denominator.symm)

theorem divide_iff (m r s z) : divide m r s = some z ↔ Grounds m r s ∧ Distribution r z := by
  rw [divide,ite_some_none_eq_some,ready_iff]
  exact ⟨fun ⟨h,e⟩ => ⟨h,e ▸ numbers h⟩,fun ⟨h,k⟩ => ⟨h,determined (numbers h) k⟩⟩

theorem burden_iff (m r s p q) : burden m r s p = some q ↔
    Grounds m r s ∧ p ∈ ids r.origin ∧ p ≠ r.debtor ∧
    q.total + returned r = face r ∧ q.count + 1 = num r := by
  unfold burden
  split
  · next k =>
    have g := (ready_iff ..).mp k
    have a := numbers g
    rw [Risk.shares]
    constructor
    · rintro ⟨_,mem,ne,rfl⟩
      exact ⟨g,mem,ne,a.conservation,a.remaining⟩
    rintro ⟨_,mem,ne,t,n⟩
    exact ⟨good g,mem,ne,equalRatio (Nat.add_right_cancel (t.trans a.conservation.symm))
      (Nat.add_right_cancel (n.trans a.remaining.symm))⟩
  · next k =>
    exact iff_of_false (by intro x; cases x) (fun h => k ((ready_iff ..).mpr h.1))

theorem shared {m r s z} (h : divide m r s = some z) :
    0 < z.loss.total ∧ 0 < z.loss.count ∧ 0 < z.increment.count ∧
    0 < z.each.count ∧ z.each.count + 1 = num r ∧
    face r * z.each.count + z.increment.total = z.each.total * num r ∧
    z.each.total + returned r = face r ∧
    burden m r s r.origin.payer = some z.each ∧
    ∀ p, burden m r s p = some z.each ↔ p ∈ ids r.origin ∧ p ≠ r.debtor := by
  obtain ⟨g,a⟩ := (divide_iff ..).mp h
  have eq := determined a (numbers g)
  subst z
  obtain ⟨b,_,_,i,f,t⟩ := Risk.balance (good g)
  obtain ⟨n,pos,_⟩ := Risk.survivors (good g)
  refine ⟨Nat.sub_pos_of_lt g.short,(total _ g.opening.basis).1,i,pos,n,f,t,?_,?_⟩
  · rw [burden,if_pos ((ready_iff ..).mpr g)]
    exact b
  intro p
  rw [burden_iff]
  exact ⟨fun k => ⟨k.2.1,k.2.2.1⟩,fun ⟨p,q⟩ => ⟨g,p,q,t,n⟩⟩



def check (m : Reading) (r : Request) (s : Sources) (p : Person) : Option Outcome :=
  if ready m r s && decide (prior r p * num r ≤ face r) then
    (Risk.claim (plain r) (failureOf r) p).map fun z =>
      ⟨unpaid r,z,settle z.total (back r p * z.count)⟩
  else none

def claim (m : Reading) (r : Request) (s : Sources) (p : Person) :=
  (check m r s p).bind fun l => if 0 < l.parts.openAmount then some (remains l) else none

structure Target (m : Reading) (r : Request) (s : Sources) (p : Person) : Prop where
  grounds : Grounds m r s
  member : p ∈ ids r.origin
  other : p ≠ r.origin.payer
  remaining : p ≠ r.debtor
  priorBound : prior r p * num r ≤ face r

structure Statement (m : Reading) (r : Request) (s : Sources) (p : Person) (l : Outcome) : Prop where
  eligible : Target m r s p
  lossCount : l.gone.count = num r
  loss : l.gone.total + returned r * num r = face r
  count : l.whole.count + 1 = num r
  total : l.whole.total + returned r = face r
  payments : Balances l.whole.total (back r p * l.whole.count) l.parts

theorem check_iff (m r s p l) : check m r s p = some l ↔ Statement m r s p l := by
  unfold check
  split
  · next ok =>
    simp only [Bool.and_eq_true,ready_iff,decide_eq_true_eq] at ok
    have a := numbers ok.1
    constructor
    · intro e
      obtain ⟨z,v,rfl⟩ := Option.map_eq_some.mp e
      obtain ⟨ne,_,i,j,rfl⟩ := (Risk.exclusion ..).mp v
      exact ⟨⟨ok.1,i,ne,j,ok.2⟩,rfl,a.missing,a.remaining,a.conservation,(settle_iff ..).mp rfl⟩
    intro v
    have k := v.eligible
    have x : unpaid r = l.gone := equalRatio (Nat.add_right_cancel
      (a.missing.trans v.loss.symm)) v.lossCount.symm
    have z : l.whole = whole r := equalRatio
      (Nat.add_right_cancel (v.total.trans a.conservation.symm))
      (Nat.add_right_cancel (v.count.trans a.remaining.symm))
    refine Option.map_eq_some.mpr ⟨l.whole,(Risk.exclusion ..).mpr
      ⟨k.other,good ok.1,k.member,k.remaining,z⟩,?_⟩
    rw [x,(settle_iff ..).mpr v.payments]
  · next k =>
    simp only [Bool.and_eq_true,ready_iff,decide_eq_true_eq] at k
    exact iff_of_false (by intro x;cases x)
      (fun h => k ⟨h.eligible.grounds,h.eligible.priorBound⟩)



theorem claim_iff (m r s p z) : claim m r s p = some z ↔
    Target m r s p ∧ z.count + 1 = num r ∧ 0 < z.total ∧
    z.total + back r p * z.count + returned r = face r := by
  simp only [claim,Option.bind_eq_some,ite_some_none_eq_some,check_iff]
  constructor
  · rintro ⟨l,b,pos,rfl⟩
    obtain ⟨i,j,k⟩ := b.payments
    have ex := k.resolve_left (Nat.ne_of_gt pos)
    refine ⟨b.eligible,b.count,pos,?_⟩
    change l.parts.openAmount + back r p * l.whole.count + returned r = face r
    have t := b.total
    omega
  rintro ⟨u,n,pos,eq⟩
  have a := numbers u.grounds
  let y := back r p * z.count
  refine ⟨⟨unpaid r,⟨z.total+y,z.count⟩,⟨y,z.total,0⟩⟩,
    ⟨u,rfl,a.missing,n,eq,?_⟩,pos,rfl⟩
  exact ⟨Nat.add_comm _ _,Nat.add_zero _,.inr rfl⟩

theorem excluded (m r s p) (out : p = r.origin.payer ∨ p = r.debtor ∨ p ∉ ids r.origin) :
    check m r s p = none ∧ claim m r s p = none := by
  have h : check m r s p = none := by
    cases k : check m r s p with
    | none => rfl
    | some l =>
      have u := ((check_iff ..).mp k).eligible
      exact (out.elim u.other (fun e => e.elim u.remaining (fun no => no u.member))).elim
  exact ⟨h,by simp [claim,h]⟩

theorem blocked {m r s} (bad : ¬ Grounds m r s) (p) :
    divide m r s = none ∧ burden m r s p = none ∧ check m r s p = none ∧
    claim m r s p = none := by
  have k := Bool.eq_false_iff.mpr (fun h => bad ((ready_iff ..).mp h))
  simp [divide,burden,claim,check,k]

theorem noSubstitution {m r s p l x} (h : check m r s p = some l)
    (alt : Risk.claim (plain r) ⟨r.debtor,x,true⟩ p = some l.whole) :
    x = returned r ∧ x = units (stream s.ledger.record s.ledger.asOf r.debtor
      s.ledger.record.steps) := by
  have k := (check_iff ..).mp h
  obtain ⟨_,a,_,_,z⟩ := (Risk.exclusion ..).mp alt
  have b := k.total
  rw [z] at b
  have eq : x = returned r := Nat.add_left_cancel ((Risk.balance a).2.2.2.2.2.trans b.symm)
  exact ⟨eq,eq.trans (fromLedger k.eligible.grounds r.debtor).1⟩

theorem noOtherReturn {m r s z} (h : divide m r s = some z) (p)
    (zero : back r p = 0) :
    claim m r s p = some z.each ↔
    p ∈ ids r.origin ∧ p ≠ r.origin.payer ∧ p ≠ r.debtor := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have bound : prior r p ≤ back r p := paid_le r p g.byCut _
  have bp : prior r p = 0 := Nat.eq_zero_of_le_zero (zero ▸ bound)
  have pos : 0 < z.each.total := by
    have l : 0 < num r := (total _ g.opening.basis).1
    have b := Nat.le_mul_of_pos_right (returned r) l
    have t := k.conservation
    have u := g.short
    omega
  rw [claim_iff]
  exact ⟨fun e => ⟨e.1.member,e.1.other,e.1.remaining⟩,
    fun ⟨i,j,v⟩ => ⟨⟨g,i,j,v,by simp [bp]⟩,k.remaining,pos,by simpa [zero] using k.conservation⟩⟩




theorem claimFromRecords (m r s p z) : claim m r s p = some z ↔
    Target m r s p ∧ z.count + 1 = num r ∧ 0 < z.total ∧
    ∃ w, s.notice = some w ∧ w.title = .recourse ∧ w.against = r.debtor ∧
      w.asOf = r.point ∧
      z.total + units (stream s.ledger.record s.ledger.asOf p s.ledger.record.steps) * z.count +
        units (stream w.history w.asOf w.against w.history.steps) = face r := by
  rw [claim_iff]
  constructor
  · rintro ⟨t,n,a,b⟩
    obtain ⟨w,k,_⟩ := t.grounds.finding
    obtain ⟨title,who,tm,x⟩ := noticePaid t.grounds k
    rw [(fromLedger t.grounds p).1,x] at b
    exact ⟨t,n,a,w,k,title,who,tm,by rw [exactSum w.history];exact b⟩
  rintro ⟨t,n,a,w,k,_,_,_,b⟩
  refine ⟨t,n,a,?_⟩
  rw [(fromLedger t.grounds p).1,(noticePaid t.grounds k).2.2.2]
  rw [exactSum w.history] at b
  exact b

theorem definitive_iff (r s p z) : claim .definitive r s p = some z ↔
    claim .onDate r s p = some z ∧ ∃ w, s.notice = some w ∧ w.fact = .finalUnpaid := by
  rw [claim_iff,claim_iff]
  constructor
  · rintro ⟨u,a⟩
    obtain ⟨g,k⟩ := (readings ..).mp u.grounds
    exact ⟨⟨{u with grounds := g},a⟩,k⟩
  rintro ⟨⟨u,a⟩,k⟩
  exact ⟨{u with grounds := (readings ..).mpr ⟨u.grounds,k⟩},a⟩

theorem onlyRequest {m m' r r' s p p' z z'} (a : claim m r s p = some z)
    (b : claim m' r' s p' = some z') : r = r' :=
  fixed ((claim_iff ..).mp a).1.grounds ((claim_iff ..).mp b).1.grounds

theorem noEvidence {m r s} (bad : ¬ Verified r s ∨ ¬ Opening r s ∨
    ∀ w, s.notice = some w → ¬ Attests m r s.seen w) (p) :
    claim m r s p = none := by
  apply (blocked (m:=m) (r:=r) (s:=s) _ p).2.2.2
  intro h
  obtain ⟨w,n,f⟩ := h.finding
  exact bad.elim (fun k => k h.ledger) (fun k => k.elim (fun c => c h.opening)
    (fun c => c w n f))



theorem amount805 {r : Request} (v : face r = 1200) (n : num r = 3)
    {p : Person} (y : back r p = 0) (m s) :
    claim m r s p = some ⟨805,2⟩ ↔ Target m r s p ∧ returned r = 395 := by
  rw [claim_iff]
  simp only [v,n,y,Nat.zero_mul,Nat.add_zero]
  constructor
  · rintro ⟨t,_,_,k⟩
    exact ⟨t,by omega⟩
  rintro ⟨t,k⟩
  exact ⟨t,trivial,by decide,by rw [k]⟩




theorem paymentBalance {m r s p l} (k : check m r s p = some l) :
    Risk.claim (plain r) ⟨r.debtor,returned r,true⟩ p = some l.whole ∧
    burden m r s r.origin.payer = some l.whole ∧
    0 < l.whole.count ∧
    l.parts.credited + (remains l).total = l.whole.total ∧
    l.parts.credited + l.parts.extra =
      units (stream s.ledger.record s.ledger.asOf p s.ledger.record.steps) * l.whole.count ∧
    ((remains l).total = 0 ∨ l.parts.extra = 0) ∧
    (claim m r s p = none ↔ l.whole.total ≤ back r p * l.whole.count) := by
  have b := (check_iff ..).mp k
  have a := b.eligible
  have g := a.grounds
  have n := numbers g
  have z : l.whole = whole r := equalRatio
    (Nat.add_right_cancel (b.total.trans n.conservation.symm))
    (Nat.add_right_cancel (b.count.trans n.remaining.symm))
  obtain ⟨paid,received,split⟩ := b.payments
  rw [(fromLedger g p).1] at received
  refine ⟨(Risk.exclusion ..).mpr ⟨a.other,good g,a.member,a.remaining,z⟩,
    (burden_iff ..).mpr ⟨g,g.opening.basis.2.2.1,Ne.symm g.other,b.total,b.count⟩,
    ?_,paid,received,split,?_⟩
  · rw [z]
    exact (Risk.survivors (good g)).2.1
  · rw [claim,k,←exhausted_iff,(settle_iff ..).mpr b.payments]
    simp only [Option.bind]
    by_cases e : 0 < l.parts.openAmount
    · simp [e,Nat.ne_of_gt e]
    · simp [Nat.eq_zero_of_not_pos e]

end Dogma.Plural.LossFinding
