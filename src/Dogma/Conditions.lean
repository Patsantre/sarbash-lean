import Dogma.Unilateral
import Dogma.Quotation




set_option autoImplicit false
namespace Dogma.Conditions

inductive Source where | quotation | commentary
  deriving Repr, DecidableEq
inductive Change where | duty | create | use | alter | endRight | endDeal
  deriving Repr, DecidableEq

def covered : Source → Change → Bool
  | .quotation,.create | .quotation,.endDeal => false
  | _,_ => true

theorem catalogue (v : Source) (c : Change) :
    covered v c = true ↔ v = .commentary ∨ c = .duty ∨ c = .use ∨ c = .alter ∨ c = .endRight := by
  cases v <;> cases c <;> decide

inductive Power where | outside | absolute (who : Person) | mixed (who : Person)
  deriving Repr, DecidableEq

def control (b : Bond) (who : Person) (needsMore : Bool) :=
  if who == b.debtor || who == b.creditor then
     if needsMore then Power.mixed who else .absolute who
  else .outside

theorem solely (b : Bond) (x : Person) (other : Bool) :
    control b x other = .absolute x ↔ (x = b.debtor ∨ x = b.creditor) ∧ other = false := by
  unfold control
  split <;> cases other <;> simp_all

theorem joint (b : Bond) (x : Person) (other : Bool) :
    control b x other = .mixed x ↔ (x = b.debtor ∨ x = b.creditor) ∧ other = true := by
  unfold control
  split <;> cases other <;> simp_all

inductive Incident where
  | vote (voter : Person) (ballot : Key)
  | invoice (issuer addressee : Person) (debt : Key)
  | win (bidder : Person) (competition : Key)
  | external (kind : Key)
  deriving Repr, DecidableEq

structure Term where
  deal : Deal
  effective : Moment
  content : Incident
  changed : Change
  permitted : Bool
  agreed : Bool
  deriving Repr, DecidableEq

def through {α : Type} (xs : List (Item α)) (t : Moment) :=
  xs.filter (fun x => x.time.through t)

def occurred (a : Term) (xs : List (Item Incident)) (t : Moment) :=
  xs.any (fun e => e.deal == a.deal && e.what == a.content && e.time.inside a.effective t)

def supports (v : Source) (a : Term) (xs : List (Item Incident)) (t : Moment) :=
  covered v a.changed && a.permitted && a.agreed && Trace.ordered (through xs t) && occurred a xs t

theorem positive (v : Source) (a : Term) (xs : List (Item Incident)) (t : Moment) :
    supports v a xs t = true ↔ covered v a.changed = true ∧ a.permitted = true ∧
      a.agreed = true ∧ Trace.Admissible (through xs t) ∧ ∃ e ∈ xs, e.deal = a.deal ∧ e.what = a.content ∧
        a.effective.through e.time = true ∧ e.time.through t = true := by
  simp [supports,Trace.ordered_iff,occurred,Moment.inside,List.any_eq_true,and_assoc]

structure OptionTerm where
  issuer : Person
  buyer : Person
  ballot : Key
  share : Key
  price : Nat
  deal : Deal
  since : Moment
  agreed : Bool
  deriving Repr, DecidableEq

def purchase (v : Source) (c : Change) (a : OptionTerm) (xs : List (Item Incident)) (t : Moment) :=
  let clause : Term := ⟨a.deal,a.since,.vote a.issuer a.ballot,c,true,a.agreed⟩
  if (c == .create || c == .use) && a.issuer != a.buyer && supports v clause xs t then
    some (a.buyer,a.share,a.price)
  else none

theorem purchase_iff (v : Source) (c : Change) (a : OptionTerm) (xs : List (Item Incident))
    (t : Moment) (b k n : Nat) :
    purchase v c a xs t = some (b,k,n) ↔
      (c = .create ∨ c = .use) ∧ a.issuer ≠ a.buyer ∧ covered v c = true ∧ a.agreed = true ∧
      Trace.Admissible (through xs t) ∧ (∃ e ∈ xs, e.deal = a.deal ∧ e.what = .vote a.issuer a.ballot ∧
       a.since.through e.time = true ∧ e.time.through t = true) ∧
        a.buyer = b ∧ a.share = k ∧ a.price = n := by
  unfold purchase
  dsimp only
  split <;> rename_i h <;>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,positive,true_and,and_assoc] at h
  · simp [h,and_assoc,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  · exact iff_of_false (by simp) (by
      intro z
      exact h ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1⟩)


def monetary (b : Bond) :=
  b.debtor != b.creditor && b.conduct==.doAct && b.basis==.agreement && decide (0<b.units) &&
    match b.object with | .money _ => true | _ => false

theorem monetary_iff (b : Bond) : monetary b=true ↔
    b.debtor≠b.creditor ∧ b.conduct=.doAct ∧ b.basis=.agreement ∧ 0<b.units ∧ ∃ c,b.object=.money c := by
  cases h : b.object <;> simp [monetary,h,and_assoc]

def byInvoice (b : Bond) (since t : Moment) (xs : List (Item Incident)) :=
  monetary b && supports .quotation ⟨b.deal,since,.invoice b.creditor b.debtor b.key,.duty,true,true⟩ xs t

theorem bill_iff (b : Bond) (since t : Moment) (xs : List (Item Incident)) :
    byInvoice b since t xs = true ↔ monetary b=true ∧ Trace.Admissible (through xs t) ∧ ∃ e ∈ xs, e.deal = b.deal ∧
      e.what = .invoice b.creditor b.debtor b.key ∧ since.through e.time = true ∧ e.time.through t = true := by
  simp [byInvoice,positive,covered]

theorem unique (v a xs t) (ok : supports v a xs t=true) (x y : Item Incident)
    (p : x ∈ xs) (q : y ∈ xs) (d : x.time.through t=true) (e : y.time.through t=true)
    (same : x.uid=y.uid) : x=y :=
  Trace.unique_id ((positive ..).mp ok).2.2.2.1
    (List.mem_filter.mpr ⟨p,d⟩) (List.mem_filter.mpr ⟨q,e⟩) same

def fallingRate (oldRate newRate contractRate : Nat) :=
  if newRate < oldRate then (Scale.mk newRate oldRate).exact contractRate else none

theorem decline_iff (oldRate newRate contractRate result : Nat) :
    fallingRate oldRate newRate contractRate = some result ↔
      newRate < oldRate ∧ result * oldRate = contractRate * newRate := by
  unfold fallingRate
  split
  · next h => simp [Scale.exact_iff,h,show 0 < oldRate by omega]
  · next h => simp [h]

structure Acceleration where
  citizen : Bool
  mortgageCredit : Bool
  clauseOnLoss : Bool
  oldPrice : Nat
  currentPrice : Nat
  deriving Repr, DecidableEq

def challenged (m : Acceleration) := m.citizen && m.mortgageCredit && m.clauseOnLoss
def triggered (m : Acceleration) := m.clauseOnLoss && decide (m.currentPrice < m.oldPrice)
def byLoss (m : Acceleration) := triggered m && !challenged m

theorem defect (m : Acceleration) :
    challenged m = true ↔ m.citizen = true ∧ m.mortgageCredit = true ∧ m.clauseOnLoss = true := by
  simp [challenged,and_assoc]
theorem irrespective (m : Acceleration) (p : Nat) (h : challenged m = true) :
    challenged {m with currentPrice:=p} = true ∧ byLoss {m with currentPrice:=p} = false := by
  have k : challenged {m with currentPrice:=p} = true := h
  simp [byLoss,k]

end Dogma.Conditions
