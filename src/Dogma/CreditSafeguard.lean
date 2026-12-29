import Dogma.CreditSafeguardFile




set_option autoImplicit false
namespace Dogma.CreditSafeguard
open Competition Replacement

structure Report where
  portion : Portion
  cap : Nat
  actual : Sale
  control : Sale
  securityLoss : Nat
  loss : Nat
  deriving Repr, DecidableEq


def Report.restricted (z : Report) : Bool := decide (0 < z.loss)



def compareSales (d : Dossier) (p : Portion) (cap : Nat) (e : Option Order) : Report :=
  let sale := sell (rights p) cap d.file.funds d.market.bids
  let a := sale (cutoff d e)
  let b := sale d.market.close
  ⟨p,cap,a,b,b.awards.security.old - a.awards.security.old,b.collected - a.collected⟩




def evaluate (d : Dossier) (e : Option Order) : Option Report :=
  (title d).bind fun pc =>
    if executable d pc.1 e then some (compareSales d pc.1 pc.2 e) else none



def Result (d : Dossier) (e : Option Order) (z : Report) :=
  Title d z.portion z.cap ∧ Timely d z.portion e ∧
  Distribution (rights z.portion) z.cap d.file.funds d.market.bids (cutoff d e) z.actual ∧
  Distribution (rights z.portion) z.cap d.file.funds d.market.bids d.market.close z.control ∧
  z.actual.awards.security.old + z.securityLoss = z.control.awards.security.old ∧
  z.actual.collected + z.loss = z.control.collected

theorem possible_iff (d e) : (∃ z, evaluate d e = some z) ↔
    ∃ p cap, Title d p cap ∧ Timely d p e := by
  simp only [evaluate,Option.bind_eq_some,← title_iff,← executable_iff]
  constructor
  · rintro ⟨z,⟨p,cap⟩,h,g⟩
    split at g
    · exact ⟨p,cap,h,by assumption⟩
    · contradiction
  · rintro ⟨p,cap,h,g⟩
    exact ⟨_,(p,cap),h,if_pos g⟩

theorem security_eq (r cap funds bs t) :
    (sell r cap funds bs t).awards.security.old = min r.original (min cap (best t bs)) := rfl

theorem calculate (d p cap e) (tk : Title d p cap) (run : Timely d p e) :
    Result d e (compareSales d p cap e) := by
  have pos := (positive_iff ..).mpr run.2.2.2.2
  have mono := best_mono d.market.bids run.2.2.2.1
  have late := Nat.lt_of_lt_of_le pos mono
  refine ⟨tk,run,(distribution_iff ..).mpr ⟨pos,rfl⟩,
    (distribution_iff ..).mpr ⟨late,rfl⟩,?_,?_⟩
  · simp only [compareSales,security_eq]
    omega
  · simp only [compareSales,collected_eq]
    omega

theorem evaluate_iff (d e z) : evaluate d e = some z ↔ Result d e z := by
  rw [evaluate,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨p,cap⟩,tk,h⟩
    split at h
    · rename_i run
      cases h
      exact calculate d p cap e ((title_iff ..).mp tk) ((executable_iff ..).mp run)
    · contradiction
  · obtain ⟨p,cap,a,b,s,l⟩ := z
    rintro ⟨tk,run,left,right,h,k⟩
    obtain ⟨_,ha⟩ := (distribution_iff ..).mp left
    obtain ⟨_,hb⟩ := (distribution_iff ..).mp right
    refine ⟨(p,cap),(title_iff ..).mpr tk,?_⟩
    rw [if_pos ((executable_iff ..).mpr run)]
    simp only [compareSales,Option.some.injEq,Report.mk.injEq,true_and]
    change a = sell (rights p) cap d.file.funds d.market.bids (cutoff d e) at ha
    change b = sell (rights p) cap d.file.funds d.market.bids d.market.close at hb
    rw [← ha,← hb]
    change a.awards.security.old + s = b.awards.security.old at h
    change a.collected + l = b.collected at k
    exact ⟨rfl,rfl,by omega,by omega⟩



theorem replay (d e z) (h : evaluate d e = some z) :
    evaluate d none = some ⟨z.portion,z.cap,z.control,z.control,0,0⟩ := by
  obtain ⟨tk,run,_,b,_⟩ := (evaluate_iff ..).mp h
  exact (evaluate_iff ..).mpr ⟨tk,without_order _ _ _ run,b,b,rfl,rfl⟩



theorem priority_both (d e z) (h : evaluate d e = some z) :
    ∀ s, s = z.actual ∨ s = z.control →
      s.awards.security ∈ outcomes .originalFirst (rights z.portion) s.pool ∧
      s.awards.security ∈ outcomes .protectsAlone (rights z.portion) s.pool ∧
      s.awards.money ∈ outcomes .originalFirst
        (after (rights z.portion) s.awards.security) d.file.funds ∧
      s.awards ∈ combined .originalFirst (rights z.portion) true s.pool d.file.funds := by
  obtain ⟨_,_,a,b,_⟩ := (evaluate_iff ..).mp h
  intro s hs
  have fit : Fits .originalFirst (rights z.portion) true s.pool d.file.funds s.awards := by
    rcases hs with rfl | rfl
    · exact a.2.2.2.2
    · exact b.2.2.2.2
  have prior : s.awards.security ∈ outcomes .originalFirst (rights z.portion) s.pool :=
    (all_iff ..).mpr fit.1
  exact ⟨prior,(alone_iff ..).mpr prior,(all_iff ..).mpr fit.2.1,(both_iff ..).mpr fit⟩



theorem balances (d e z) (h : evaluate d e = some z) :
    z.actual.collected + z.loss = z.control.collected ∧
    z.control.awards.shortfall.original + z.loss = z.actual.awards.shortfall.original ∧
    z.actual.awards.security.old + z.securityLoss = z.control.awards.security.old ∧
    z.loss ≤ z.securityLoss ∧ z.securityLoss ≤ z.control.pool - z.actual.pool ∧
    z.actual.pool ≤ z.control.pool ∧ z.loss ≤ z.portion.remaining := by
  obtain ⟨_,time,a,b,x,y⟩ := (evaluate_iff ..).mp h
  have left := (stock (priority_both _ _ _ h _ (.inl rfl)).2.2.2).1
  have right := (stock (priority_both _ _ _ h _ (.inr rfl)).2.2.2).1
  have mono := best_mono d.market.bids time.2.2.2.1
  refine ⟨y,?_,x,?_⟩
  · unfold Sale.collected at y
    omega
  · rw [(distribution_iff ..).mp a |>.2, (distribution_iff ..).mp b |>.2] at x y ⊢
    simp only [collected_eq,security_eq,rights] at x y
    simp only [sell]
    omega


def CanGet (d : Dossier) (p : Portion) (cap : Nat) (e : Option Order) (n : Nat) :=
  Reach (rights p) cap d.file.funds d.market.bids (cutoff d e) n

theorem opportunities (d e z) (h : evaluate d e = some z) (n : Nat) :
    (CanGet d z.portion z.cap e n ↔ n ≤ z.actual.collected) ∧
    (CanGet d z.portion z.cap none n ↔ n ≤ z.control.collected) := by
  obtain ⟨_,_,a,b,_⟩ := (evaluate_iff ..).mp h
  obtain ⟨pa,ea⟩ := (distribution_iff ..).mp a
  obtain ⟨pb,eb⟩ := (distribution_iff ..).mp b
  rw [ea,eb]
  exact ⟨reach_iff _ _ _ _ _ n pa,reach_iff _ _ _ _ _ n pb⟩



theorem lost_iff (d e z) (h : evaluate d e = some z) (n : Nat) :
    (CanGet d z.portion z.cap none n ∧ ¬CanGet d z.portion z.cap e n) ↔
    z.actual.collected < n ∧ n ≤ z.actual.collected + z.loss := by
  obtain ⟨a,b⟩ := opportunities _ _ _ h n
  rw [a,b,(balances _ _ _ h).1]
  omega



theorem restricted_iff (d e z) (h : evaluate d e = some z) :
    z.restricted = true ↔
      ∃ a, e = some a ∧ ∃ n,
        CanGet d z.portion z.cap none n ∧ ¬CanGet d z.portion z.cap (some a) n := by
  rw [Report.restricted,decide_eq_true_eq]
  constructor
  · intro pos
    have lost := (lost_iff _ _ _ h (z.actual.collected+1)).mpr ⟨by omega,by omega⟩
    cases e with
    | none => exact False.elim (lost.2 lost.1)
    | some a => exact ⟨a,rfl,_,lost⟩
  · rintro ⟨a,rfl,n,lost⟩
    have bounds := (lost_iff _ _ _ h n).mp lost
    omega

theorem unharmed_iff (d e z) (h : evaluate d e = some z) :
    z.loss = 0 ↔
      ∀ n, CanGet d z.portion z.cap none n → CanGet d z.portion z.cap e n := by
  have balance := (balances _ _ _ h).1
  constructor
  · intro zero n hn
    obtain ⟨a,b⟩ := opportunities _ _ _ h n
    have := b.mp hn
    exact a.mpr (by omega)
  · intro all
    obtain ⟨a,b⟩ := opportunities _ _ _ h z.control.collected
    have := a.mp (all _ (b.mpr (Nat.le_refl _)))
    omega



def LaterBid (d : Dossier) (e : Option Order) (price : Nat) :=
  ∃ b ∈ d.market.bids, (cutoff d e).earlier b.opens = true ∧
    b.opens.through d.market.close = true ∧ price < b.price

theorem loss_iff_later_bid (d e z) (h : evaluate d e = some z) :
    let price := best (cutoff d e) d.market.bids
    0 < z.loss ↔ price < z.cap ∧ price + d.file.funds < z.portion.remaining ∧
      LaterBid d e price := by
  obtain ⟨_,_,a,b,_,bal⟩ := (evaluate_iff ..).mp h
  obtain ⟨pa,ea⟩ := (distribution_iff ..).mp a
  obtain ⟨pb,eb⟩ := (distribution_iff ..).mp b
  let price := best (cutoff d e) d.market.bids
  have better : LaterBid d e price ↔ price < best d.market.close d.market.bids := by
    obtain ⟨_,_,now⟩ := (top_iff ..).mpr ⟨pa,rfl⟩
    obtain ⟨_,⟨u,mem,active,eq⟩,later⟩ := (top_iff ..).mpr ⟨pb,rfl⟩
    constructor
    · rintro ⟨v,m,_,ok,gt⟩
      exact Nat.lt_of_lt_of_le gt (later v m ok)
    · intro gt
      have high : price < u.price := by rw [eq]; exact gt
      refine ⟨u,mem,?_,active,high⟩
      have no : ¬u.opens.through (cutoff d e) = true :=
        fun ready => Nat.not_lt_of_le (now u mem ready) high
      rw [Moment.before_iff]
      simp only [Moment.through_iff] at no
      omega
  change 0 < z.loss ↔ price < z.cap ∧ price + d.file.funds < z.portion.remaining ∧
    LaterBid d e price
  rw [better]
  rw [ea,eb,collected_eq,collected_eq] at bal
  simp only [rights] at bal
  simp only [price]
  omega

end Dogma.CreditSafeguard
