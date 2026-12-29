import Dogma.GoodsMagnitude




set_option autoImplicit false
namespace Dogma.Plural.RecourseGoods.Magnitude
open External
open External.Schedule.Expense (duty names othersDue)

def assess (a : Review) (s : Standard) :=
  if allowed a && Active.wholeThing (group a.r.x.c) && (duty a.r).face == 1 then
    (resolve a (.value s)).bind fun v =>
      if a.r.internal.all (accepts a v.object) then some v else none
  else none

structure Assumptions (a : Review) (s : Standard) (v : Measure) : Prop where
  origin : Origin a
  single : Active.wholeThing (group a.r.x.c) = true
  one : (duty a.r).face = 1
  value : Warrant a (.value s) v
  repayments : Returns a v.object

theorem assess_iff (a s v) : assess a s = some v ↔ Assumptions a s v := by
  have e : assess a s = some v ↔ (Origin a ∧ Active.wholeThing (group a.r.x.c) = true ∧
      (duty a.r).face = 1) ∧ Warrant a (.value s) v ∧ Returns a v.object := by
    unfold assess
    split
    · rename_i h
      simp only [Bool.and_eq_true,allowed_iff,beq_iff_eq,and_assoc] at h
      simp only [Option.bind_eq_some,resolve_iff,ite_some_none_eq_some,returns_iff]
      exact ⟨fun ⟨v,w,r,e⟩ => by subst v; exact ⟨h,w,r⟩,
        fun ⟨_,w,r⟩ => ⟨v,w,r,rfl⟩⟩
    · rename_i h
      simp only [Bool.and_eq_true,allowed_iff,beq_iff_eq,and_assoc] at h
      simp [h]
  exact e.trans ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨⟨h.origin,h.single,h.one⟩,h.value,h.repayments⟩⟩

theorem uniquePrice {a s v} (h : Assumptions a s v) : ∃ q,
    a.quote = some q ∧ q.file = duty a.r ∧ q.atTime = a.r.x.asOf ∧ q.standard = s ∧
    q.confirmed = .yes ∧ 0 < q.price ∧ v.object = .money s.currency ∧ v.factor = q.price := by
  rcases h.value with ⟨e,_⟩ | ⟨u,q,e,p⟩
  · cases e
  cases e
  exact ⟨q,p⟩

theorem noSplit {a : Review} (h : Active.wholeThing (group a.r.x.c) = true) (p) :
    demand a .inKind p = none := by
  have n : ¬ Grounds a := fun g => Bool.noConfusion (h.symm.trans g.divisible)
  simp [demand,claim,account,select,eligible_iff,n]

def valuation (a : Review) (m : Standard) (p : Person) :=
  (assess a m).bind fun v =>
    if p ∈ othersDue a.r then some (row a v p) else none

theorem valuation_iff (a m p o q z) : valuation a m p = some ⟨o,q,z⟩ ↔
    p ∈ names a.r ∧ p ≠ a.r.payer ∧
    ∃ v, Assumptions a m v ∧ o = v.object ∧ q.total = (duty a.r).face * v.factor ∧
      q.count = (names a.r).length ∧
      ∃ n, Tally a.cut p a.r.internal n ∧ Balances q.total (n*q.count) z := by
  simp only [valuation,Option.bind_eq_some,assess_iff,ite_some_none_eq_some,
    External.Schedule.Expense.othersDue,List.mem_filter,bne_iff_ne,← tally_iff,← settle_iff]
  constructor
  · rintro ⟨v,h,⟨i,j⟩,e⟩
    cases e
    exact ⟨i,j,v,h,rfl,rfl,rfl,_,rfl,rfl⟩
  rintro ⟨i,j,v,h,rfl,f,c,n,rfl,rfl⟩
  have b : q = nominal a v := BurdenSeveral.ratio f c
  subst q
  exact ⟨v,h,⟨i,j⟩,rfl⟩


def outstanding (a : Review) (m : Standard) (p : Person) :=
  (valuation a m p).bind fun l =>
    if 0 < l.account.openAmount then
      some (l.object,Ratio.mk l.account.openAmount l.share.count)
    else none

theorem outstanding_iff (a m p o q) : outstanding a m p = some (o,q) ↔
    p ∈ names a.r ∧ p ≠ a.r.payer ∧ 0 < q.total ∧ q.count = (names a.r).length ∧
    ∃ v, Assumptions a m v ∧ o = v.object ∧ ∃ n, Tally a.cut p a.r.internal n ∧
      q.total + n*q.count = (duty a.r).face * v.factor := by
  simp only [outstanding,Option.bind_eq_some,ite_some_none_eq_some,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨o',u,z⟩,h,k,rfl,rfl⟩
    obtain ⟨i,j,v,g,e,f,c,n,b,d⟩ := (valuation_iff ..).mp h
    obtain ⟨d₁,d₂,d₃⟩ := d
    change 0 < z.openAmount at k
    refine ⟨i,j,k,c,v,g,e,n,b,?_⟩
    change z.openAmount + n*u.count = _
    omega
  rintro ⟨i,j,k,c,v,g,rfl,n,b,d⟩
  let u := nominal a v
  have t : Balances u.total (n*u.count) ⟨n*u.count,q.total,0⟩ := by
    have e : u.count = q.count := c.symm
    rw [e]
    exact ⟨(Nat.add_comm ..).trans d,Nat.add_zero _,.inr rfl⟩
  exact ⟨⟨v.object,u,⟨n*u.count,q.total,0⟩⟩,
    (valuation_iff ..).mpr ⟨i,j,v,g,rfl,rfl,rfl,n,b,t⟩,k,rfl,BurdenSeveral.ratio rfl c.symm⟩



def wholeUnits (a : Review) (m : Standard) (p : Person) :=
  (outstanding a m p).bind fun z =>
    z.2.integer.map fun n => Demand.mk a.r.payer p .doAct z.1 n

theorem wholeUnits_iff (a m p d) : wholeUnits a m p = some d ↔
    d.byWhom = a.r.payer ∧ d.against = p ∧ d.conduct = .doAct ∧
    ∃ q, outstanding a m p = some (d.object,q) ∧ d.quantity*q.count = q.total := by
  simp only [wholeUnits,Option.bind_eq_some,Option.map_eq_some',Plural.integer_iff]
  constructor
  · rintro ⟨⟨o,q⟩,h,n,⟨_,g⟩,rfl⟩
    exact ⟨rfl,rfl,rfl,q,h,g⟩
  rintro ⟨g,k,z,q,h,e⟩
  have c := ((outstanding_iff ..).mp h).2.2.2.1
  refine ⟨(d.object,q),h,d.quantity,⟨by dsimp; rw [c]; exact Nat.zero_lt_succ _,e⟩,?_⟩
  cases d
  simp_all

theorem exhausted {a m p o q z} (e : valuation a m p = some ⟨o,q,z⟩) :
    (outstanding a m p = none ↔ q.total ≤ paid a.cut p a.r.internal * q.count) ∧
    z.credited + z.openAmount = q.total ∧
    z.credited + z.extra = paid a.cut p a.r.internal * q.count := by
  obtain ⟨_,_,_,_,_,_,_,n,h,t⟩ := (valuation_iff ..).mp e
  rw [← (tally_iff ..).mpr h] at t
  refine ⟨?_,t.1,t.2.1⟩
  obtain ⟨_,_,_⟩ := t
  simp [outstanding,e]
  omega

end Dogma.Plural.RecourseGoods.Magnitude
