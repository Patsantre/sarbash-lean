import Dogma.VoluntaryBonusRefusal
import Dogma.Gain



set_option autoImplicit false
namespace Dogma.Conditions.VoluntaryBonus
open Music


def credit (f : File) (e : Item Delivery) : Option Nat :=
  if f.facts == .yes && decide (f.outside ∈ f.pass) &&
      enrichment f.music e f.cut == .agreement then some e.what.units
  else none

def Backed (f : File) (e : Item Delivery) :=
  let a := observed f.music f.cut
  f.facts = .yes ∧ f.outside ∈ f.pass ∧
  a.concert.time.through f.cut = true ∧ proper a = true ∧ assessable a e.time = true ∧
  e ∈ a.payments ∧ Qualifies a.bonus e ∧ e.uid ∈ a.voluntary ∧ liked a e.time = true ∧
  ∃ n, Received a.bonus e.time a.payments n ∧ n ≤ a.bonus.units

theorem credit_iff (f : File) (e : Item Delivery) (n : Nat) :
    credit f e = some n ↔ Backed f e ∧ e.what.units = n := by
  have check : (f.facts == .yes && decide (f.outside ∈ f.pass) &&
      enrichment f.music e f.cut == .agreement) = true ↔ Backed f e := by
    simp only [Backed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,defense,and_assoc]
  unfold credit
  split
  · next h => simp [check.mp h]
  · next h => simp [mt check.mpr h]

variable {f : File} {e : Item Delivery}

theorem Backed.support (h : Backed f e) : supported f.music e f.cut = true :=
  (supported_iff ..).mpr h.2.2

theorem Backed.money (h : Backed f e) : ∃ c, e.what.object = .money c := by
  have p := h.2.2.2.1
  simp only [proper,Bool.and_eq_true,and_assoc] at p
  obtain ⟨c,u⟩ := ((monetary_iff _).mp p.1).2.2.2.2
  have direct := h.2.2.2.2.2.2.1
  exact ⟨c,direct.2.2.1.2.2.2.1.symm.trans u⟩



def reverseClaim (e : Item Delivery) : Bond :=
  {Gain.restore e with basis := .enrichment}

def transfer (e : Item Delivery) (currency basis : Nat) : Item Gain.Transfer :=
  ⟨e.uid,e.deal,e.time,⟨e.what.giver,e.what.recipient,currency,e.what.units,basis,true⟩⟩




def recovery (f : File) (e : Item Delivery) (q : Bond) : Option (Option Bond) :=
  if q = reverseClaim e then
    match e.what.object with
    | .money c => (credit f e).map fun n => Gain.recover (transfer e c n)
    | _ => none
  else none

theorem noExcess (e : Item Delivery) (c : Nat) :
    Gain.recover (transfer e c e.what.units) = none := by
  simp [Gain.recover, transfer]

theorem recovery_iff (g : File) (p : Item Delivery) (q : Bond) (result : Option Bond) :
    recovery g p q = some result ↔
    q = reverseClaim p ∧ Backed g p ∧ result = none := by
  by_cases h : Backed g p
  · obtain ⟨c,u⟩ := h.money
    have v := (credit_iff g p _).mpr ⟨h,rfl⟩
    by_cases s : q = reverseClaim p <;>
      simp [recovery,s,h,u,v,noExcess,eq_comm (a := result)]
  · have v : credit g p = none := by
      cases a : credit g p
      · rfl
      · exact False.elim (h ((credit_iff ..).mp a).1)
    cases u : p.what.object <;> simp [recovery,v,u,h]




def without (g : File) (p : Item Delivery) : File :=
  {g with music := {g.music with payments := g.music.payments.erase p}}

def paired (g : File) (p : Item Delivery) (q : Bond) :=
  let refusal := without g p
  recognize refusal == some true && rest refusal == p.what.units &&
    recovery g p q == some none

theorem paired_iff (g : File) (p : Item Delivery) (q : Bond) :
    paired g p q = true ↔
    History (without g p) p.what.units ∧ SafeRefusal (without g p) p.what.units ∧
    q = reverseClaim p ∧ Backed g p := by
  simp only [paired,Bool.and_eq_true,beq_iff_eq,refusal_iff,recovery_iff,and_true]
  constructor
  · rintro ⟨⟨⟨k,h,s⟩,a⟩,b⟩
    have e := h.amount.symm.trans a
    subst k
    exact ⟨h,s,b⟩
  · rintro ⟨h,s,b⟩
    exact ⟨⟨⟨_,h,s⟩,h.amount⟩,b⟩

theorem erase_volume (b : Bond) (t : Moment) (p : Item Delivery)
    (took : p.time.through t = true) (ok : Qualifies b p)
    (xs : List (Item Delivery)) (mem : p ∈ xs) :
    volume b t xs = volume b t (xs.erase p) + p.what.units := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    by_cases same : a = p
    · subst a
      simp [List.erase,volume,took,direct_iff,ok,Nat.add_comm]
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      have diff : (a == p) = false := by simp [same]
      simp [List.erase,diff,volume,ih tail,Nat.add_assoc]

theorem paid_in_full {q : Bond} (ok : paired f e q = true) :
    Received f.music.bonus f.cut f.music.payments f.music.bonus.units ∧
    rest f = 0 ∧ f.music.fee.direct e = false ∧
    Music.collectible .author (without f e).music f.cut = some 0 ∧
    enrichment f.music e f.cut = .agreement := by
  obtain ⟨h,_,_,b⟩ := (paired_iff ..).mp ok
  obtain ⟨m,t⟩ := Music.before_cut _ _ _ b.support
  have good : Qualifies f.music.bonus e := b.2.2.2.2.2.2.1
  have amt := erase_volume _ _ e t good _ m
  obtain ⟨n,credited,u⟩ := h.2.2.2.2.2.1.2
  have prev : volume f.music.bonus f.cut (f.music.payments.erase e) = n :=
    (received_iff ..).mpr credited
  have total : volume f.music.bonus f.cut f.music.payments = f.music.bonus.units :=
    amt.trans ((congrArg (· + e.what.units) prev).trans u)
  exact ⟨(received_iff ..).mp total,by simp [rest,balance,settle,total],
    Music.apart (observed f.music f.cut) e b.2.2.2.1 ((direct_iff ..).mpr good),
    (Music.never_forced ..).mpr h.2.1,(defense ..).mpr b.2.2⟩

end Dogma.Conditions.VoluntaryBonus
