import Dogma.TermsAcquiredExercise
import Dogma.CessionConservation




set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Cession.TermsAcquired.Again
open TermsAt Mail

def subsequent (f : Case) (t : Moment) :=
  before (f.payments.filter (fun p => f.move.date.earlier p.time)) t
def events (f : Case) (s : State) (t : Moment) :=
  f.journal s ++ subsequent f t

theorem reaches {f : Case} {s t} (k : f.move.date.through t = true) :
    (events f s t).filter (fun x => x.time.through t)=events f s t := by
  apply TermsAt.allSeen
  intro x m
  rcases Joint.append.mp m with p|p
  · rcases Joint.append.mp p with e|e
    · obtain ⟨y,v,rfl⟩ := List.mem_map.mp e
      have g := (List.mem_filter.mp v).2
      change y.time.through t=true
      simp only [Moment.through_iff] at k g ⊢
      omega
    · have z : x=f.entry s := by simpa using e
      rw [z]; exact k
  · obtain ⟨y,v,rfl⟩ := List.mem_map.mp p
    exact (List.mem_filter.mp v).2

theorem splitAt (b : Box) (s : State) (xs ys : List (Item Action)) :
    Mail.run b s (xs++ys)=(Mail.run b s xs).bind (fun r => Mail.run b r ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append,Mail.run]
    cases Mail.next b s e with
    | none => rfl
    | some u => exact ih u

theorem history {f s z t} (k : ledger f=some (s,z)) (time : f.move.date.through t=true)
    (u : State) : Mail.review f.initial f.box t (events f s t)=some u ↔
      Trace.Admissible (events f s t) ∧ History f.box z (subsequent f t) u := by
  have w := replay k
  have j : Mail.run f.box (beginAt f.initial) (f.journal s)=some z := by
    rw [Mail.checked] at w
    have all : (f.journal s).filter (fun x => x.time.through f.move.date)=f.journal s := by
      apply TermsAt.allSeen
      intro x m
      rcases Joint.append.mp m with p|p
      · obtain ⟨y,v,rfl⟩ := List.mem_map.mp p
        exact (List.mem_filter.mp v).2
      · have z : x=f.entry s := by simpa using p
        rw [z]; simp [Case.entry,Moment.through]
    rw [all] at w
    exact (Mail.run_iff ..).mpr w.2
  rw [Mail.checked,reaches time]
  dsimp only
  rw [←Mail.run_iff,←Mail.run_iff]
  unfold events
  rw [splitAt,j]
  rfl



theorem keep (b : Box) (t : Moment) (xs : List (Item Delivery)) (s u : State)
    (h : History b s (before xs t) u) :
    u.current={s.current with b:={s.current.b with units:=u.current.b.units}} ∧
    u.current.b.units≤s.current.b.units ∧ u.history=s.history := by
  induction xs generalizing s with
  | nil =>
    change History b s [] u at h
    cases h
    exact ⟨rfl,Nat.le_refl _,rfl⟩
  | cons e xs ih =>
    cases g : e.time.through t with
    | false =>
      simp [before,g] at h
      exact ih _ h
    | true =>
      rw [←Mail.run_iff] at h
      simp only [before,List.filter_cons,g,if_true,List.map_cons,Mail.run] at h
      obtain ⟨z,p,q⟩ := Option.bind_eq_some.mp h
      have a : z=consume b s e := by
        simp only [Mail.next] at p
        split at p
        · contradiction
        split at p
        · contradiction
        exact (Option.some.inj p).symm
      subst z
      obtain ⟨v,d,k⟩ := ih _ ((Mail.run_iff ..).mp q)
      exact ⟨v,Nat.le_trans d (Nat.sub_le ..),k⟩

variable {α : Type} [DecidableEq α]

def close (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α)) (t : Moment) := do
  let (v,a) ← choose f xs r i
  if f.move.date.through t && t.through f.asOf then
    let u ← Mail.review f.initial f.box t (events f a.prior t)
    some (v,a,u)
  else none

theorem branch {β : Type} (c : Prop) [Decidable c] (a : Option β) (z : β) :
    (if c then a else none) = some z ↔ c ∧ a=some z := by
  by_cases h : c <;> simp [h]

theorem close_iff (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α)) (t v a u) :
    close f xs r i t=some (v,a,u) ↔
      Established r v ∧ Text f xs i v a ∧ f.move.date.through t=true ∧
      t.through f.asOf=true ∧ Trace.Admissible (events f a.prior t) ∧
      History f.box a.acquired (subsequent f t) u := by
  simp only [close,bind,Option.bind_eq_some,branch,Bool.and_eq_true,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v,a⟩,j,⟨d,e⟩,z,h,rfl,rfl,rfl⟩
    obtain ⟨g,m⟩ := (choose_iff ..).mp j
    exact ⟨g,m,d,e,(history ((ledger_iff ..).mpr ⟨m.facts,m.shift⟩) d _).mp h⟩
  rintro ⟨g,m,d,e,h⟩
  exact ⟨(v,a),(choose_iff ..).mpr ⟨g,m⟩,⟨d,e⟩,u,
    (history ((ledger_iff ..).mpr ⟨m.facts,m.shift⟩) d _).mpr h,rfl,rfl,rfl⟩

theorem balance {f : Case} {xs : Sheet α} {r : Rules} {i : Option (Edit α)} {t v a u}
    (h : close f xs r i t=some (v,a,u)) :
    u.current={f.initial with b:={f.initial.b with creditor:=f.move.next,units:=u.current.b.units}} ∧
    u.history=[f.move] ∧ u.current.b.units ≤ a.acquired.current.b.units ∧
    u.current.b.units+u.toHolder+u.toOthers=f.initial.b.units ∧
    u.toHolder+u.toOthers+u.ineffective=Mail.cash (events f a.prior t) := by
  obtain ⟨_,m,d,_,x,y⟩ := (close_iff ..).mp h
  have k := (ledger_iff ..).mpr ⟨m.facts,m.shift⟩
  have q := (history k d u).mpr ⟨x,y⟩
  have c := Mail.no_duplicate _ _ _ _ _ q
  rw [reaches d] at c
  have p := preserved k
  obtain ⟨n,l,j⟩ := keep f.box t (f.payments.filter (fun p => f.move.date.earlier p.time))
    a.acquired u y
  rw [p.2.2.1] at n
  exact ⟨n,j.trans p.2.1,l,c.1,c.2.1⟩

end Dogma.Cession.TermsAcquired.Again
