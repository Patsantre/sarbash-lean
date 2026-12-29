import Dogma.TransferTariffCosts
import Dogma.CessionCalendar




set_option autoImplicit false
namespace Dogma.Cession.TransferTariff

structure Account where
  dueOld : Nat
  dueBuyer : Nat
  unsplit : Nat
  gross : Nat
  paid : Nat
  net : Int
  burden : Nat
  deriving Repr, DecidableEq

def cash (h : Story) (t : Moment) (s : Share) : Account :=
  let ordinary := h.x.r.b.units + single h
  let actual := h.old.credit.amount + h.buyer.credit.amount + fees h
  let r := received h t
  ⟨s.prior.b.units - h.old.credit.amount, s.acquired.b.units - h.buyer.credit.amount,
    ordinary, actual, r, (actual : Int) - r, actual - (ordinary + r)⟩


def Flows (h : Story) (t : Moment) (s : Share) (a : Account) : Prop :=
  a.dueOld + h.old.credit.amount = s.prior.b.units ∧
  a.dueBuyer + h.buyer.credit.amount = s.acquired.b.units ∧
  a.unsplit = h.x.r.b.units + single h ∧
  a.gross = h.x.r.b.units + fees h ∧
  a.paid = received h t ∧ a.net + a.paid = (a.gross : Int) ∧
  ((a.net ≤ a.unsplit ∧ a.burden = 0) ∨
    (a.net > a.unsplit ∧ a.net = (a.unsplit : Int) + a.burden))

theorem cash_iff {h : Story} {t s} (title : Title h.x t s) (w : Wires h t s) (a) :
    cash h t s = a ↔ Flows h t s a := by
  obtain ⟨_,_,_,_,_,p,q,total⟩ := two_credits title w
  cases a
  simp only [cash,Account.mk.injEq,Flows]
  omega

structure Report where
  rights : Share
  account : Account
  ground : Cost.Origin
  claim : Option Cost.Balance
  deriving Repr, DecidableEq

def report (h : Story) (v : Cost.Reading) (t : Moment) (s : Share) : Report :=
  ⟨s, cash h t s, scopeOf h v t, legal h v t⟩

def run (h : Story) (v : Cost.Reading) (t : Moment) : Option Report := do
  let s ← transfer h.x t
  if wires h t s && verified h t then some (report h v t s) else none

def Outcome (h : Story) (v : Cost.Reading) (t : Moment) (z : Report) : Prop :=
  Title h.x t z.rights ∧ Wires h t z.rights ∧ Refunds h t ∧
  Flows h t z.rights z.account ∧ Ground h v z.ground ∧ Law h v t z.ground z.claim

theorem run_iff (h v t z) : run h v t = some z ↔ Outcome h v t z := by
  cases z with
  | mk s a o y =>
    change run h v t = some ⟨s,a,o,y⟩ ↔
      Title h.x t s ∧ Wires h t s ∧ Refunds h t ∧
      Flows h t s a ∧ Ground h v o ∧ Law h v t o y
    simp only [run,bind,Option.bind_eq_some]
    constructor
    · rintro ⟨u,p,q⟩
      split at q
      · next valid =>
        simp only [Bool.and_eq_true] at valid
        obtain ⟨w,r⟩ := valid
        have ht := (transfer_iff ..).mp p
        have hw := (wires_iff ..).mp w
        have hr := (verified_iff ..).mp r
        obtain ⟨rfl,rfl,rfl,rfl⟩ := Report.mk.inj (Option.some.inj q)
        exact ⟨ht,hw,hr,(cash_iff ht hw _).mp rfl,(legal_iff ht hr ..).mp ⟨rfl,rfl⟩⟩
      · contradiction
    · rintro ⟨ht,hw,hr,ha,ho⟩
      obtain ⟨p,q⟩ := (legal_iff ht hr ..).mpr ho
      refine ⟨s,(transfer_iff ..).mpr ht,?_⟩
      simp only [(wires_iff ..).mpr hw,(verified_iff ..).mpr hr,Bool.and_self,if_true,report,
        (cash_iff ht hw _).mpr ha,p,q]

theorem exists_iff (h v t) :
    (∃ z, run h v t = some z) ↔ ∃ s, Title h.x t s ∧ Wires h t s ∧ Refunds h t := by
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨a,b,c,_⟩ := (run_iff ..).mp ok
    exact ⟨z.rights,a,b,c⟩
  · rintro ⟨s,a,b,c⟩
    exact ⟨report h v t s,(run_iff ..).mpr
      ⟨a,b,c,(cash_iff a b _).mp rfl,(legal_iff a c ..).mp ⟨rfl,rfl⟩⟩⟩

theorem principal {h v t z} (ok : run h v t = some z) :
    z.rights.prior.b.units = h.x.r.b.units - h.x.bargain.quantity ∧
    z.rights.acquired.b.units = h.x.bargain.quantity ∧
    h.old.credit.amount + h.buyer.credit.amount = h.x.r.b.units ∧
    z.account.dueOld = 0 ∧ z.account.dueBuyer = 0 := by
  obtain ⟨a,b,_,f,_⟩ := (run_iff ..).mp ok
  obtain ⟨x,y,_⟩ := shares a
  obtain ⟨_,_,_,_,_,p,q,_⟩ := two_credits a b
  obtain ⟨l,r,_⟩ := f
  omega

theorem boundary {h v t z} (ok : run h v t = some z) :
    z.account.burden = fees h - single h - received h t ∧
    (z.account.net ≤ z.account.unsplit ↔ z.account.burden = 0) ∧
    (z.account.burden = 0 ↔
      h.old.invoice.charged + h.buyer.invoice.charged ≤ single h + received h t) ∧
    (0 < z.account.burden ↔ single h + received h t < fees h) := by
  obtain ⟨_,_,_,⟨_,_,a,b,c,d,e⟩,_⟩ := (run_iff ..).mp ok
  unfold fees at *
  omega


theorem no_burden_iff (h v t) :
    (∃ z, run h v t = some z ∧ z.account.net ≤ z.account.unsplit) ↔
    (∃ s, Title h.x t s ∧ Wires h t s ∧ Refunds h t) ∧
    fees h ≤ single h + received h t := by
  constructor
  · rintro ⟨z,ok,le⟩
    obtain ⟨_,e,f,_⟩ := boundary ok
    exact ⟨(exists_iff ..).mp ⟨z,ok⟩,f.mp (e.mp le)⟩
  · rintro ⟨p,le⟩
    obtain ⟨z,ok⟩ := (exists_iff h v t).mpr p
    obtain ⟨_,e,f,_⟩ := boundary ok
    exact ⟨z,ok,e.mpr (f.mpr le)⟩

theorem before_refund {h v t z} (ok : run h v t = some z) (p : received h t = 0) :
    z.account.burden = 0 ↔ fees h ≤ single h := by
  rw [(boundary ok).2.2.1,p,Nat.add_zero]
  rfl



theorem bundle {h v t z} (ok : run h v t = some z) :
    Bundle.moneyBurden h.x.r.b.units h.x.bargain.quantity (fees h - single h) (received h t) =
      (z.rights.acquired.b.units, z.rights.prior.b.units, h.x.r.b.units + z.account.burden) := by
  obtain ⟨a,b,_⟩ := principal ok
  rw [a,b,(boundary ok).1]
  rfl

theorem ordinary_iff {h v t z} (ok : run h v t = some z) :
    z.claim.isSome = true ↔
    yes h.x.m h.x.m.debtor h.x.m.date h.x.facts.approvals = false ∧
    (v = .proposal ∨ h.x.citizen = true) ∧ h.special = false := by
  obtain ⟨a,_,r,_,g⟩ := (run_iff ..).mp ok
  obtain ⟨_,p⟩ := (legal_iff a r ..).mpr g
  rw [← p, legal]
  by_cases u : scopeOf h v t = .usual
  · rw [if_pos u]
    exact iff_of_true rfl (and_assoc.mp ((ground_iff a ..).mp u))
  · rw [if_neg u]
    exact iff_of_false (by decide) (fun k => u ((ground_iff a ..).mpr (and_assoc.mpr k)))

theorem balance {h v t z c} (ok : run h v t = some z) (p : z.claim = some c) :
    c.move = h.x.m ∧ c.unit = h.x.unit ∧ c.base = recoverable h v ∧
    c.offset = min (received h t) c.base ∧ c.openSum = c.base - received h t ∧
    c.excess = received h t - c.base := by
  obtain ⟨_,_,_,_,_,l⟩ := (run_iff ..).mp ok
  rw [p] at l
  obtain ⟨_,m,u,b,f,g,d⟩ := l
  exact ⟨m,u,b,by omega,by omega,by omega⟩

theorem joint_iff {h v t z c} (ok : run h v t = some z) (p : z.claim = some c)
    (person n) :
    Cost.demand c h.x.m.debtor person h.x.unit n = true ↔
      (person = h.x.m.old ∨ person = h.x.m.next) ∧
      0 < n ∧ received h t + n ≤ recoverable h v := by
  obtain ⟨m,u,b,_,o,_⟩ := balance ok p
  rw [Cost.demand_iff,m,u,o,b]
  simp only [true_and]
  apply and_congr_right; intro _
  apply and_congr_right; intro pos
  omega




theorem remainders {h v t z c} (ok : run h v t = some z) (p : z.claim = some c) :
    c.openSum ≤ z.account.burden ∧
    (z.account.burden = 0 ↔
      c.openSum = 0 ∧ fees h - single h - c.base ≤ c.excess) ∧
    (c.excess = 0 → (z.account.burden = 0 ↔
      c.base = fees h - single h ∧ c.openSum = 0)) ∧
    (c.base = fees h - single h → z.account.burden = c.openSum) := by
  obtain ⟨_,_,b,_,o,e⟩ := balance ok p
  have a := (amount_bounds h v).1
  have d := (boundary ok).1
  omega



theorem same_history (h t v w) :
    (run h v t).map (fun z => (z.rights,z.account)) =
    (run h w t).map (fun z => (z.rights,z.account)) := by
  cases a : transfer h.x t with
  | none => simp [run,a]
  | some s =>
    cases b : wires h t s && verified h t <;> simp only [run,a,Option.bind_eq_bind,
      Option.bind,b,Bool.false_eq_true,if_false,if_true,Option.map,report]



theorem full_base_iff {h v t z} (ok : run h v t = some z) :
    (∃ c, z.claim = some c ∧ c.base = fees h - single h) ↔
    Covered h v ∧ h.special = false ∧
    (0 < firstExtra h → Qualifies h.old.invoice v) ∧
    (0 < secondExtra h → Qualifies h.buyer.invoice v) := by
  rw [← (amount_bounds h v).2, ← and_assoc]
  have u : z.claim.isSome = true ↔ Covered h v ∧ h.special = false := by
    rw [ordinary_iff ok,Covered,and_assoc]
  rw [← u]
  cases p : z.claim with
  | none => simp
  | some c => simp [(balance ok p).2.2.1]

open Bank Bank.Price

theorem rates {h v t z} (ok : run h v t = some z) :
    h.old.invoice.charged = amount h.old.tariff h.banks.was ∧
    h.buyer.invoice.charged = amount h.buyer.tariff h.banks.now := by
  obtain ⟨a,⟨_,_,_,_,d,g,k⟩,_⟩ := (run_iff ..).mp ok
  have line (l : Pair.Line) (key n) (s : Settled h t l key n) :
      ∃ b, whereTo h.banks key = some b ∧ amount l.tariff b = l.invoice.charged := by
    have q := (settled_iff ..).mpr s
    simp only [settled,Bool.and_eq_true,beq_iff_eq] at q
    obtain ⟨_,_,_,_,_,p,_⟩ := (price ..).mp q.2
    rw [q.1.1.2] at p
    exact p
  obtain ⟨_,_,_,f,c,_⟩ := d
  obtain ⟨b,j,y⟩ := line _ _ _ g
  obtain ⟨b',j',y'⟩ := line _ _ _ k
  simp [whereTo,f,c,Ne.symm a.2.2.1] at j j'
  rw [← y,← y',← j,← j']
  exact ⟨rfl,rfl⟩

theorem tariff_iff {h v t z} (ok : run h v t = some z) :
    z.account.burden = 0 ↔
    amount h.old.tariff h.banks.was + amount h.buyer.tariff h.banks.now ≤
      amount h.whole h.banks.was + received h t := by
  rw [(boundary ok).2.2.1,(rates ok).1,(rates ok).2]
  rfl

theorem flat {h v t z} (ok : run h v t = some z)
    (f : amount h.old.tariff h.banks.was = single h)
    (g : amount h.buyer.tariff h.banks.now = single h) :
    z.account.burden = single h - received h t := by
  rw [(boundary ok).1, fees, (rates ok).1, (rates ok).2, f, g]
  omega

end Dogma.Cession.TransferTariff
