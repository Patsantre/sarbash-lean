import Dogma.NoticeStandard
import Dogma.ImmediateAmountReport



set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

def firstMark : List Mark → Option Mark
  | [] => none
  | x::xs =>
    match firstMark xs with
    | none => some x
    | some y => some (if x.1.through y.1 then x else y)

theorem empty (xs) : firstMark xs = none ↔ xs=[] := by
  cases xs with
  | nil => simp [firstMark]
  | cons a xs => cases h : firstMark xs <;> simp [firstMark,h]

theorem start (xs : List Mark) (m : Mark) (h : firstMark xs=some m) :
    m ∈ xs ∧ ∀ x ∈ xs, m.1.through x.1=true := by
  induction xs generalizing m with
  | nil => contradiction
  | cons a xs ih =>
    cases e : firstMark xs with
    | none =>
      have g := (empty _).mp e
      subst xs
      have t : a=m := Option.some.inj h
      subst m
      simp [Moment.through_iff]
    | some b =>
      obtain ⟨j,k⟩ := ih b e
      simp only [firstMark,e,Option.some.injEq] at h
      split at h
      · next ab =>
        subst m
        refine ⟨List.mem_cons_self ..,fun x v => ?_⟩
        rcases List.mem_cons.mp v with rfl|i
        · simp [Moment.through_iff]
        · exact Bundle.Standard.through_earlier _ _ _ ab (k x i)
      · next ab =>
        subst m
        refine ⟨List.mem_cons_of_mem _ j,fun x v => ?_⟩
        rcases List.mem_cons.mp v with rfl|i
        · simp only [Moment.through_iff] at ab ⊢
          omega
        · exact k x i

theorem earlier_of_through {a b c : Moment}
    (x : a.through b=true) (y : b.earlier c=true) : a.earlier c=true := by
  simp only [Moment.through_iff,Moment.earlier,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at *
  omega

theorem through_of_earlier {a b c : Moment}
    (x : a.earlier b=true) (y : b.through c=true) : a.earlier c=true := by
  simp only [Moment.through_iff,Moment.earlier,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at *
  omega

theorem firstTrue {xs : List Mark} {m} (h : firstMark xs=some m)
    (f : consistentAt xs=true) :
    m.2=true ↔ ∃ x ∈ xs, x.2=true := by
  obtain ⟨j,k⟩ := start xs m h
  obtain ⟨b,u⟩ := (Bundle.Standard.possible xs).mp f
  constructor
  · exact fun p => ⟨m,j,p⟩
  · rintro ⟨x,t,v⟩
    have a := u _ j
    have c := (u _ t).symm.trans v
    cases b with
    | none => contradiction
    | some d => exact a.trans (Bundle.Standard.through_earlier _ _ _ (k _ t) c)

def on (t : Moment) (v : Trigger) (ys : List Rated) := firstMark (marks t v ys)

def observed (k : Moment) (x : Option Mark) :=
  x.any fun m => m.1.earlier k

def timelyBefore (k : Moment) (x : Option Mark) :=
  x.any fun m => m.1.earlier k && m.2

theorem seen (t k v ys) :
    observed k (on t v ys) = Bundle.occurred t k v ys := by
  rw [Bool.eq_iff_iff,Bundle.action]
  unfold on
  cases h : firstMark (marks t v ys) with
  | none =>
    constructor
    · intro e;contradiction
    · rintro ⟨y,j,a,e,_⟩
      have r := (Bundle.Standard.dated t v ys (a.time,Bundle.grade v y)).mpr ⟨y,j,a,e,rfl⟩
      rw [(empty _).mp h] at r
      contradiction
  | some m =>
    obtain ⟨p,b⟩ := start _ _ h
    constructor
    · intro w
      obtain ⟨y,g,a,e,rfl⟩ := (Bundle.Standard.dated ..).mp p
      exact ⟨y,g,a,e,w⟩
    · rintro ⟨y,j,a,e,k⟩
      have r := (Bundle.Standard.dated t v ys (a.time,Bundle.grade v y)).mpr ⟨y,j,a,e,rfl⟩
      exact earlier_of_through (b _ r) k

theorem soon (t k v ys) (same : consistentAt (marks t v ys)=true) :
    timelyBefore k (on t v ys) = Bundle.prompt t k v ys := by
  rw [Bool.eq_iff_iff,Bundle.proved]
  unfold on
  cases h : firstMark (marks t v ys) with
  | none =>
    constructor
    · intro e;contradiction
    · rintro ⟨y,j,_,a,e,_⟩
      have r := (Bundle.Standard.dated t v ys (a.time,Bundle.grade v y)).mpr ⟨y,j,a,e,rfl⟩
      rw [(empty _).mp h] at r
      contradiction
  | some m =>
    obtain ⟨p,b⟩ := start _ _ h
    change (m.1.earlier k && m.2)=true ↔ _
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨w,g⟩
      obtain ⟨y,j,a,e,rfl⟩ := (Bundle.Standard.dated ..).mp p
      exact ⟨y,j,g,a,e,w⟩
    · rintro ⟨y,j,g,a,e,k⟩
      have r := (Bundle.Standard.dated t v ys (a.time,Bundle.grade v y)).mpr ⟨y,j,a,e,rfl⟩
      exact ⟨earlier_of_through (b _ r) k,(firstTrue h same).mpr ⟨_,r,g⟩⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox
