import Dogma.TransferTariffHistory



set_option autoImplicit false
namespace Dogma.Cession.TransferTariff
open Bank Bank.Price

def relevant (h : Story) (e : Item Delivery) :=
  let m := h.x.m
  decide (e.uid ∉ ids h) && m.date.earlier e.time &&
  e.time != h.old.wire.ordered && e.time != h.old.credit.booked &&
  e.time != h.buyer.wire.ordered && e.time != h.buyer.credit.booked &&
  Cost.matchesPay (facts h) ⟨e.uid,e.deal,e.time,.paid m e.what⟩ m e.what &&
  (e.what.giver == m.old || e.what.giver == m.next) && decide (0 < e.what.units)

def Repaid (h : Story) (e : Item Delivery) :=
  e.uid ∉ ids h ∧ h.x.m.date.earlier e.time = true ∧
  e.time ≠ h.old.wire.ordered ∧ e.time ≠ h.old.credit.booked ∧
  e.time ≠ h.buyer.wire.ordered ∧ e.time ≠ h.buyer.credit.booked ∧
  e.deal = h.x.m.deal ∧ e.what.forKey = h.x.m.id ∧
  e.what.recipient = h.x.m.debtor ∧ e.what.object = .money h.x.unit ∧
  (e.what.giver = h.x.m.old ∨ e.what.giver = h.x.m.next) ∧ 0 < e.what.units

theorem relevant_iff (h e) : relevant h e = true ↔ Repaid h e := by
  simp [relevant, Repaid, Cost.refund_iff, facts, Bank.source, stage, and_assoc]

def verified (h : Story) (t : Moment) :=
  let xs := byDate h.refunds t
  Trace.ordered xs && xs.all (relevant h)

def Refunds (h : Story) (t : Moment) :=
  Trace.Admissible (byDate h.refunds t) ∧
  ∀ e ∈ byDate h.refunds t, Repaid h e

theorem verified_iff (h t) : verified h t = true ↔ Refunds h t := by
  simp only [verified, Refunds, Bool.and_eq_true, Trace.ordered_iff,
    List.all_eq_true, relevant_iff]

def paidBy (p : Person) (xs : History) :=
  xs.foldr (fun e n => (if e.what.giver = p then e.what.units else 0) + n) 0

def received (h : Story) (t : Moment) :=
  (byDate h.refunds t).foldr (fun e n => e.what.units + n) 0

theorem once {h : Story} {t s} (title : Title h.x t s) (ok : Refunds h t) :
    paidBy h.x.m.old (byDate h.refunds t) + paidBy h.x.m.next (byDate h.refunds t) =
      received h t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mat,_⟩ := title
  have dif : h.x.m.old ≠ h.x.m.next := mat.2.2.2.2.1
  have valid := ok.2
  unfold received paidBy
  generalize byDate h.refunds t = ys at valid ⊢
  induction ys with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,p,_⟩ := valid e (by simp)
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    rcases p with p|p
    · simp only [List.foldr, p, dif, if_true, if_false]
      omega
    · simp only [List.foldr, p, Ne.symm dif, if_true, if_false]
      omega





def firstExtra (h : Story) := h.old.invoice.charged - single h
def secondExtra (h : Story) := h.buyer.invoice.charged - (single h - h.old.invoice.charged)

theorem one_base (h : Story) :
    firstExtra h + secondExtra h = fees h - single h := by
  unfold firstExtra secondExtra fees
  omega

def recoverable (h : Story) (v : Cost.Reading) :=
  (if eligible h.old.invoice v then firstExtra h else 0) +
  (if eligible h.buyer.invoice v then secondExtra h else 0)

def Qualifies (c : Charge) (v : Cost.Reading) : Prop :=
  c.caused = true ∧ (v = .proposal ∨ c.necessary = true)

theorem qualifies_iff (c v) : eligible c v = true ↔ Qualifies c v := by
  simp [eligible, Qualifies]

theorem amount_bounds (h v) :
    recoverable h v ≤ fees h - single h ∧
    (recoverable h v = fees h - single h ↔
      (0 < firstExtra h → Qualifies h.old.invoice v) ∧
      (0 < secondExtra h → Qualifies h.buyer.invoice v)) := by
  rw [← one_base, ← qualifies_iff, ← qualifies_iff]
  unfold recoverable
  cases eligible h.old.invoice v <;> cases eligible h.buyer.invoice v <;> simp <;> omega

def scopeOf (h : Story) (v : Cost.Reading) (t : Moment) :=
  Cost.source v (facts h) t

def Covered (h : Story) (v : Cost.Reading) :=
  yes h.x.m h.x.m.debtor h.x.m.date h.x.facts.approvals = false ∧
  (v = .proposal ∨ h.x.citizen = true)

def Ground (h : Story) (v : Cost.Reading) : Cost.Origin → Prop
  | .usual => Covered h v ∧ h.special = false
  | .special => Covered h v ∧ h.special = true
  | .outside => ¬ Covered h v

theorem ground_iff {h : Story} {t s} (title : Title h.x t s) (v o) :
    scopeOf h v t = o ↔ Ground h v o := by
  have tr := (transfer_iff ..).mpr title
  rw [transfer, if_pos title.2.2.2.2.1] at tr
  have ch := ((place_iff ..).mp tr).2.2.2.2
  have c : Cost.Covers v (facts h) t ↔ Covered h v := by
    exact ⟨fun p => p.2.2, fun p => ⟨⟨s,ch⟩,⟨h.x.bargain,rfl⟩,p⟩⟩
  obtain ⟨a,b,d⟩ := Cost.source_iff v (facts h) t
  rw [c] at a b d
  cases o
  · exact d
  · exact b
  · exact a

def legal (h : Story) (v : Cost.Reading) (t : Moment) : Option Cost.Balance :=
  if scopeOf h v t = .usual then
    let xs := byDate h.refunds t
    some (Cost.pay h.x.m h.x.unit (recoverable h v)
      (paidBy h.x.m.old xs) (paidBy h.x.m.next xs))
  else none



def Law (h : Story) (v : Cost.Reading) (t : Moment) (o : Cost.Origin) :
    Option Cost.Balance → Prop
  | none => o ≠ .usual
  | some z => o = .usual ∧ z.move = h.x.m ∧ z.unit = h.x.unit ∧
    z.base = recoverable h v ∧ z.offset + z.openSum = z.base ∧
    z.offset + z.excess = received h t ∧ (z.openSum = 0 ∨ z.excess = 0)

theorem legal_iff {h : Story} {t s} (title : Title h.x t s) (ok : Refunds h t)
    (v o y) :
    (scopeOf h v t = o ∧ legal h v t = y) ↔ Ground h v o ∧ Law h v t o y := by
  rw [← ground_iff title]
  by_cases same : scopeOf h v t = o
  · subst o
    cases y with
    | none => simp [Law,legal]
    | some z =>
      by_cases active : scopeOf h v t = .usual
      · simp only [legal,active,if_true,Option.some.injEq,Law,true_and,Cost.pay_iff,
          Cost.Calculated,once title ok]
        constructor
        · rintro ⟨m,u,b,p,q,d⟩; exact ⟨m,u,b,p.trans b.symm,q,d⟩
        · rintro ⟨m,u,b,p,q,d⟩; exact ⟨m,u,b,p.trans b,q,d⟩
      · simp [legal,Law,active]
  · simp [same]

end Dogma.Cession.TransferTariff
