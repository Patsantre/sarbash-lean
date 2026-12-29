import Dogma.AssumedSaleNet
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Assumption.Defence.Price.Net
open Obligations.DebtAssumption
open Obligations.ReciprocalPerformance
open Obligations.Surety (saleDispute)

def sheet (rows : List Delivered) (cash : List (Time × Nat)) : Journal :=
  rows.map (fun e => ⟨.provider,e.time.day,e.event⟩) ++
    cash.map (fun p => ⟨.customer,p.1.day,p.2⟩)

def dispatch (f : Defence.File) (p : Bill) (c : Time) :=
  Obligations.ClaimTransfer.rowsThrough f.agreement.ref.debt ⟨0,0⟩ c p.delivered true

def heard (f : Defence.File) (p : Bill) (c : Time) (j : Journal) (b : Bool) :=
  saleDispute (money p).exchange f.agreement.ref.debt p.terms j c.day b

theorem sources (f : Defence.File) (p : Bill) (c u : Time) (b : Bool)
    (a : Aged.Trial) (z : Running Key Person f.debt.claim.quantity) (q : Decision)
    (h : f.priceClaims (money p) c u b=.ok a) (j : f.atTime c u=.ok (z,q)) :
    ∃ rows d r,dispatch f p c=.ok rows ∧ heard f p c (sheet rows z.credited) b=.ok (d,r) ∧
      f.claims c u (fun _ => id) none (some (d.overduePrincipal-r.suspendedPrice))=.ok a := by
  unfold Obligations.DebtAssumption.File.priceClaims at h
  simp only [bind,Except.bind,j] at h
  split at h
  · cases h
  cases g : dispatch f p c with
  | error e =>
    unfold dispatch at g
    simp only [money,g,Except.mapError] at h
    cases h
  | ok ys =>
    refine ⟨ys,?_⟩
    simp only [true_and]
    unfold dispatch at g
    cases v : heard f p c (sheet ys z.credited) b with
    | error e =>
      unfold heard sheet at v
      simp only [money] at v
      simp only [money,g,Except.mapError,v] at h
      cases h
    | ok w =>
      obtain ⟨d,r⟩ := w
      refine ⟨d,r,rfl,?_⟩
      unfold heard sheet at v
      simp only [money] at v
      simp only [money,g,Except.mapError,v] at h
      exact h

theorem closed (f : Defence.File) (r : Rights Key Person) (p : Bill) (c u : Time)
    (k : Series) (b : Bool) (a : Aged.Trial)
    (h : ∃ v,inspect f r (some p) c u k b=.ok v ∧ v.hearing=some a)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d)) (due : Aged.Ripe f c) (owes : d.mode.owesIncoming=true)
    (ordinary : p.terms.courtWithoutOwnPerformance .provider=false) :
    ∃ rows n,dispatch f p c=.ok rows ∧ a.remaining=z.account.remaining ∧
      n≤a.remaining ∧ n≤net p.exchange (sheet rows z.credited) c.day ∧
      a.againstIncoming=Aged.demand f n := by
  obtain ⟨x,j,_,bill,_⟩ := origin _ _ _ _ _ _ _ _ h
  cases j
  obtain ⟨ys,debt,answer,g,t,l⟩ := sources _ _ _ _ _ _ _ _ bill ok
  have upper : debt.overduePrincipal-answer.suspendedPrice≤net p.exchange (sheet ys z.credited) c.day :=
    (reduced _ _ _ _ _ _ _ _ t ordinary).1
  let m := debt.overduePrincipal-answer.suspendedPrice
  have names := ((auditAt ..).mp h).1
  have e := Aged.remaining f c u (some m) z d ok due owes names
  simp only [Aged.decided,Roll.useCase,(Roll.names ..).mpr names,if_true,m,l,Except.toOption,Option.map,Option.some.injEq,Prod.mk.injEq] at e
  by_cases b : f.statusFor f.agreement.ref.incoming c d.effective=.enforceable
  · refine ⟨ys,min z.account.remaining m,g,e.1,?_,?_,e.2.2.trans (by rw [if_pos b];rfl)⟩
    · rw [e.1];exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right ..) upper
  exact ⟨ys,0,g,e.1,Nat.zero_le _,Nat.zero_le _,e.2.2.trans (by rw [if_neg b];rfl)⟩

theorem exhausted (f r p c u k b a)
    (h : ∃ v,inspect f r (some p) c u k b=.ok v ∧ v.hearing=some a)
    (z : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (z,d)) (due : Aged.Ripe f c) (owes : d.mode.owesIncoming=true)
    (ordinary : p.terms.courtWithoutOwnPerformance .provider=false)
    (ys) (items : dispatch f p c=.ok ys)
    (paid : p.exchange.value .provider (supplied p.exchange (sheet ys z.credited) .provider c.day) ≤
      supplied p.exchange (sheet ys z.credited) .customer c.day) :
    a.againstIncoming=none := by
  obtain ⟨rows,n,g,_,_,m,l⟩ := closed f r p c u k b a h z d ok due owes ordinary
  have eq := Except.ok.inj (g.symm.trans items)
  cases eq
  rw [net,Nat.sub_eq_zero_of_le paid] at m
  have q : n=0 := by omega
  rw [l,q]
  rfl
end Dogma.Assumption.Defence.Price.Net
