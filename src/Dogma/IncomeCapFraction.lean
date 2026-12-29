import Dogma.IncomeCapShare
set_option autoImplicit false
namespace Dogma.IncomeCap.Share
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)




structure Writing where
  papers : Papers
  creditor : Clause
  surety : Clause
  deriving Repr, DecidableEq

def term (w : Writing) := w.creditor=w.surety ∧ Valid w.creditor
instance (w : Writing) : Decidable (term w) := by unfold term; infer_instance

def take (c : Clause) (a : Report) := min (units c a.exposed) a.amount

def adjust (c : Clause) (a : Report) : Report :=
  {a with request:=if take c a=0 then none else a.request.map fun r => {r with qty:=take c a}}

def read (w : Writing) (p : Plan) (t : Moment) (xs : Journal) :=
  if term w then (asOf w.papers p t xs).map (adjust w.creditor) else none

def Based (w : Writing) (p : Plan) (t : Moment) (xs : Journal) (a : Report) :=
  term w ∧ Answer w.papers (cut p t) t (seen xs t) a

theorem read_iff (w p t xs z) :
    read w p t xs=some z ↔ ∃ a, Based w p t xs a ∧ adjust w.creditor a=z := by
  unfold read Based
  simp only [←asOf_iff]
  split <;> simp_all [Option.map_eq_some']

theorem motives (w : Writing) (p t xs r fee) :
    read {w with papers:={w.papers with reason:=r,side:=fee}} p t xs=read w p t xs := by
  rfl

theorem projection (c : Clause) (a : Report) :
    (adjust c a).amount=take c a ∧ ((adjust c a).request=none ↔ take c a=0) := by
  by_cases z : take c a=0
  · simp [Report.amount,adjust,z]
  cases h : a.request with
  | none => simp [take,Report.amount,h] at z
  | some r => simp [Report.amount,adjust,z,h]

theorem take_eq {w p t xs a} (h : Based w p t xs a) :
    take w.creditor a=capped w.papers.creditor.signed.terms.limit (units w.creditor a.exposed) := by
  have r := (bounds _ _ _ _ _ ((asOf_iff ..).mpr h.2)).1
  have e := upper h.1.2 a.exposed
  unfold take
  rw [r]
  unfold capped
  cases w.papers.creditor.signed.terms.limit <;> simp <;> omega



def Sized (c : Clause) (l : Option Nat) (u n : Nat) :=
  ∃ m, Rounded c u m ∧ n≤m ∧ (∀ b, l=some b → n≤b) ∧ (n=m ∨ l=some n)

theorem take_iff {w p t xs a} (h : Based w p t xs a) (n : Nat) :
    take w.creditor a=n ↔ Sized w.creditor w.papers.creditor.signed.terms.limit a.exposed n := by
  rw [take_eq h]
  simp only [Sized,←units_iff h.1.2,capped]
  cases w.papers.creditor.signed.terms.limit <;> simp <;> omega

theorem charge {w p t xs z} (ok : read w p t xs=some z) (r : Suit) :
    z.request=some r ↔ 0<r.qty ∧
       Sized w.creditor w.papers.creditor.signed.terms.limit z.exposed r.qty ∧
       r=⟨p.price.creditor,w.papers.creditor.signed.terms.third,
         w.papers.creditor.signed.terms.deed,p.price.key,.money p.currency,r.qty⟩ := by
  obtain ⟨a,h,rfl⟩ := (read_iff ..).mp ok
  change (adjust _ a).request=some r ↔ _ ∧ Sized _ _ a.exposed _ ∧ _
  rw [←take_iff h]
  obtain ⟨_,_,_,_,_,_,req⟩ := h.2
  by_cases zero : take w.creditor a=0
  · simp [adjust,zero]; omega
  have u : 0<a.exposed := by
    have le := Nat.le_trans (Nat.min_le_left _ a.amount) (upper h.1.2 a.exposed)
    unfold take at zero
    omega
  have r0 := (req _).mpr ⟨u,rfl⟩
  rw [adjust]
  simp only [r0, if_neg zero,Option.map,Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨Nat.pos_of_ne_zero zero,rfl,rfl⟩
  · rintro ⟨_,eq,rhs⟩
    rw [eq]
    exact rhs.symm

theorem noSecondClaim {w p t xs z} (ok : read w p t xs=some z) :
    z.amount≤z.exposed ∧ z.exposed≤z.account.openAmount ∧
    (z.request=none ↔ z.amount=0) := by
  obtain ⟨a,h,rfl⟩ := (read_iff ..).mp ok
  have b := bounds _ _ _ _ _ ((asOf_iff ..).mpr h.2)
  have pr := projection w.creditor a
  rw [pr.1]
  exact ⟨Nat.le_trans (Nat.min_le_right _ _) b.2.1,b.2.2.1,pr.2⟩

theorem oldReport (w : Writing) (ok : term w) (all : w.creditor.part=w.creditor.total)
    (p t xs) : read w p t xs=asOf w.papers p t xs := by
  rw [read,if_pos ok]
  cases h : asOf w.papers p t xs with
  | none => rfl
  | some a =>
    have b := bounds _ _ _ _ _ h
    have eq : take w.creditor a=a.amount := by
      unfold take
      rw [whole ok.2 all]
      omega
    have keep : adjust w.creditor a=a := by
      cases e : a.request with
      | none => simp [adjust,eq,Report.amount,e]; rw [←e]
      | some r =>
        have pos := b.2.2.2.2 r e
        simp [adjust,eq,Report.amount,e,Nat.ne_of_gt pos]
        change {a with request:=some r}=a
        rw [←e]
    exact congrArg some keep
end Dogma.IncomeCap.Share
