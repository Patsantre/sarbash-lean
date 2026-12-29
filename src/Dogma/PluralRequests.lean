import Dogma.PluralShared
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Plural.External.Schedule
open Active

def may (x : History) (d k : Person) (m : Nat) (z : View) :=
  ready x d k m && (ticks x.c d k).any fun n => decide (m≤left x d k n z)

def Entitled (x : History) (d k : Person) (m : Nat) (z : View) :=
  x.c.atDebt.due.through x.asOf=true ∧ late x.c.atDebt d k x.asOf=false ∧
    0<m ∧ (wholeThing (group x.c)=false ∨ m=(file x.c).face*x.c.scale) ∧
    ∃ n,ticks x.c d k=some n ∧ m+value (picked z.chosen) (entries x d k)≤n

theorem entitled (x d k m z) : may x d k m z=true ↔ Entitled x d k m z := by
  simp only [may,Entitled,ready,current,rightSize,Bool.and_eq_true,Bool.not_eq_true,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,left]
  cases ticks x.c d k with
  | none => simp [Option.any]
  | some n =>
    simp [Option.any]
    intro _ _ _ _
    omega

def ask (x : History) (d k : Person) (m : Nat) :=
  if (ticks x.c d k).isSome then read x (fun z => some (may x d k m z)) else none

theorem claim (x d k m b) : ask x d k m=some b ↔
    (∃ n,ticks x.c d k=some n) ∧ Valid x ∧
      ∀ z,World x z → (Entitled x d k m z ↔ b=true) := by
  simp only [ask,←Option.isSome_iff_exists,←entitled]
  cases (ticks x.c d k).isSome <;> simp [exactly]

theorem positive (x d k m) : ask x d k m=some true ↔
    Valid x ∧ ∀ z,World x z → Entitled x d k m z := by
  simp only [claim,iff_true]
  constructor
  · exact And.right
  rintro ⟨v,h⟩
  obtain ⟨z,e⟩ := present _ v
  obtain ⟨n,k,_⟩ := (h z e).2.2.2.2
  exact ⟨⟨n,k⟩,v,h⟩

def groupReady (x : History) (ds : List Person) (k : Person) :=
  fromAll x.c && !ds.isEmpty && Many.distinct ds && ds.all fun d => (ticks x.c d k).isSome

def jointAsk (x : History) (ds : List Person) (k : Person) (m : Nat) :=
  if groupReady x ds k then read x (fun z => some (ds.all fun d => may x d k m z))
  else none

theorem joint (x ds k m b) : jointAsk x ds k m=some b ↔
    fromAll x.c=true ∧ ds≠[] ∧ Many.Distinct ds ∧ (∀ d∈ds,∃ n,ticks x.c d k=some n) ∧
    Valid x ∧ ∀ z, World x z → ((∀ d∈ds,Entitled x d k m z) ↔ b=true) := by
  have v : groupReady x ds k=true ↔
      fromAll x.c=true ∧ ds≠[] ∧ Many.Distinct ds ∧ (∀ d∈ds,∃ n,ticks x.c d k=some n) := by
    cases ds <;> simp [groupReady,List.isEmpty,Many.distinct_iff,List.all_eq_true,Option.isSome_iff_exists,and_assoc]
  rw [jointAsk]
  simp only [←and_assoc]
  split
  · rename_i h
    have f := v.mp h
    have g (z : View) : (ds.all fun d => may x d k m z)=b ↔
        ((∀ d∈ds,Entitled x d k m z) ↔ b=true) := by
      cases b <;> simp [Bool.eq_false_iff,List.all_eq_true,entitled]
    simp only [exactly,g,Option.some.injEq,and_assoc]
    exact ⟨fun l => ⟨f.1,f.2.1,f.2.2.1,f.2.2.2,l⟩,fun s => s.2.2.2.2⟩
  · rename_i h
    have u := mt v.mpr h
    simp only [and_assoc]
    exact ⟨fun g => by contradiction,fun ⟨p,r,s,e,_⟩ => False.elim (u ⟨p,r,s,e⟩)⟩

theorem together (x ds k m) : jointAsk x ds k m=some true ↔
    fromAll x.c=true ∧ ds≠[] ∧ Many.Distinct ds ∧ ∀ d∈ds,ask x d k m=some true := by
  simp only [joint,iff_true]
  constructor
  · rintro ⟨p,r,s,_,v,w⟩
    exact ⟨p,r,s,fun d e => (positive ..).mpr ⟨v,fun z a => w z a d e⟩⟩
  rintro ⟨p,r,s,h⟩
  have f := fun d e => (positive ..).mp (h d e)
  cases ds with
  | nil => contradiction
  | cons d ds =>
    exact ⟨p,r,s,fun i e => ((claim ..).mp (h i e)).1,(f d (.head _)).1,
      fun z a i e => (f i e).2 z a⟩

theorem refused (x ds k m d) (p : groupReady x ds k=true) (a : d∈ds)
    (h : ask x d k m=some false) : jointAsk x ds k m=some false := by
  obtain ⟨_,v,t⟩ := (claim ..).mp h
  simp only [groupReady,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,Option.isSome_iff_exists] at p
  have r : ds≠[] := by intro eq;subst ds;cases a
  refine (joint ..).mpr ⟨p.1.1.1,r,p.1.2,p.2,v,?_⟩
  exact fun z q => ⟨fun g => (t z q).mp (g d a),fun e => by contradiction⟩

def addressNow (x : History) (d k : Person) :=
  measuredAt x d k fun n z =>
    if toAll x.c && decide (0<left x d k n z) then some (z.address d) else none

theorem addressable (x d k u) : addressNow x d k=some u ↔
    ∃ n,ticks x.c d k=some n ∧ Valid x ∧
    ∀ z,World x z → toAll x.c=true ∧
      value (picked z.chosen) (entries x d k)<n ∧ z.address d=u := by
  simp [addressNow,measured_iff,left,Nat.sub_pos_iff_lt,and_assoc]

end Dogma.Plural.External.Schedule
