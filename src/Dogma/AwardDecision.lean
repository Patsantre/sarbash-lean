import Dogma.AwardLedger
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Injury.Selection.Awards
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)




def strict (v : Coverage) (r : DamagesRule) (a : Pair) (b : Book) (k : Remedy) (n : Nat) :=
  let f := charged b .penalty
  let h := charged b .damages
  permits r k && fits (limits v r a.charge.units a.loss.units) f h &&
    decide (n≤available v r k a.charge.units a.loss.units f h)

def checked (v : Coverage) (r : DamagesRule) (a : Pair) (b : Book) (w : Line) :=
  match w.what with
  | .filing _ | .receipt _ _ (some _) => true
  | .award y _ n => strict v r a (beforeLine b w) y.remedy n
  | .receipt k d none => strict v r a (beforeLine b w) k d.units

def compatible (v : Coverage) (r : DamagesRule) (a : Pair) (b : Book) (k : Remedy) (n : Nat) :=
  b.all (checked v r a b) && strict v r a b k n

theorem extended (v r a b k n) (h : strict v r a b k n=true) :
    permits r k=true ∧
    fits (limits v r a.charge.units a.loss.units)
      (charged b .penalty + if k=.penalty then n else 0)
      (charged b .damages + if k=.damages then n else 0)=true := by
  simp only [strict,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,(exactly _ _ _ _ _ h.1.2).mp (Nat.le_trans h.2 (bounded ..))⟩

theorem everyStep (v r a b k n) (h : compatible v r a b k n=true) (w)
    (m : w∈b) (y i u) (found : w.what=.award y i u) :
    permits r y.remedy=true ∧
    fits (limits v r a.charge.units a.loss.units)
      (charged (beforeLine b w) .penalty + if y.remedy=.penalty then u else 0)
      (charged (beforeLine b w) .damages + if y.remedy=.damages then u else 0)=true := by
  have z := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1 w m
  simp only [checked,found] at z
  exact extended _ _ _ _ _ _ z

def plans (lock : Lock) (t : Event) (s : Moment) (b : Book) (x : Item Action)
    (src : Option Source) :=
  allowed lock t x.time s (b.filterMap action++[x]) src

def ready (t : Event) (s : Moment) (b : Book) (x : Item Action) (src : Option Source)
    (e : Redress.Cap.Entry) (a : Pair) :=
  sound t a s b x && joins t e a && knownSource src &&
  decide (t.obligation.debtor≠t.obligation.creditor)

def resolve (v lock t s b x src e a n) :=
  let rules := plans lock t s b x src
  ready t s b x src e a && !rules.isEmpty &&
  rules.all fun r => compatible v r a b x.what.remedy n

theorem resolves (v lock t s b x src e a n) :
    resolve v lock t s b x src e a n=true ↔
    ready t s b x src e a=true ∧ plans lock t s b x src≠[] ∧
      ∀ r∈plans lock t s b x src, (∀ w∈b, checked v r a b w=true) ∧
        strict v r a b x.what.remedy n=true := by
  have list (xs : List DamagesRule) : xs.isEmpty=false ↔ xs≠[] := by
    cases xs <;> simp [List.isEmpty]
  simp [resolve,compatible,list,List.all_eq_true,and_assoc]

theorem together (v lock t s b x src e a n)
    (h : resolve v lock t s b x src e a n=true) :
    ∃ r ∈ plans lock t s b x src, (∀ w∈b, checked v r a b w=true) ∧
      strict v r a b x.what.remedy n=true := by
  obtain ⟨_,ne,u⟩ := (resolves ..).mp h
  cases g : plans lock t s b x src with
  | nil => exact False.elim (ne g)
  | cons r rs =>
    rw [g] at u
    exact ⟨r,List.mem_cons_self ..,u r (List.mem_cons_self ..)⟩

theorem noDouble (v lock t s b x src e a n)
    (h : resolve v lock t s b x src e a n=true)
    (r : DamagesRule.offset∈plans lock t s b x src) :
    amount b (paid .penalty)+amount b (paid .damages)+
      unpaid b .penalty+unpaid b .damages+n ≤ max a.charge.units a.loss.units := by
  obtain ⟨k,_,u⟩ := (resolves ..).mp h
  simp only [ready,Bool.and_eq_true] at k
  obtain ⟨_,_,_,_,f,d⟩ := (sound_iff ..).mp k.1.1.1
  have p := accounted _ _ f
  have l := accounted _ _ d
  have z := ((offset ..).mp (extended _ _ _ _ _ _ (u .offset r).2).2).2.2
  cases o : x.what.remedy <;> simp [o] at z <;> omega

theorem separately (v lock t s b x src e a n)
    (h : resolve v lock t s b x src e a n=true)
    (r : DamagesRule.offset∈plans lock t s b x src) :
    n≤sought v x.what.remedy .offset a.loss.units (amount b (paid .penalty))
      (amount b (paid .damages)) (remaining .after .offset a.charge.units a.loss.units none
        (amount b (paid .penalty)) (amount b (paid .damages))) := by
  obtain ⟨k,_,u⟩ := (resolves ..).mp h
  simp only [ready,Bool.and_eq_true] at k
  obtain ⟨_,_,_,_,f,d⟩ := (sound_iff ..).mp k.1.1.1
  have p := accounted _ _ f
  have l := accounted _ _ d
  have z := (u .offset r).2
  simp only [strict,Bool.and_eq_true,decide_eq_true_eq] at z
  rw [←offsetAlone]
  apply Nat.le_trans z.2
  rw [←p,←l]
  unfold available
  split
  · omega
  · exact withPrior ..
end Dogma.Injury.Selection.Awards
