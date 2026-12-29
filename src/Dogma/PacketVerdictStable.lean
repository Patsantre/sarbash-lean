import Dogma.PacketVerdictPayment




set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Dogma.Guarantee.PacketVerdict
open Recourse.Inside (File)
open Recourse.Inside.Copy.Inventory (leaves put)
open Call.Bundle.Revision (Closed fill witness)

def edge (x : File) (b : Bool) := put x (fill b (leaves x))

def Bad (xs : List Call.Annexure) := ∃ a ∈ xs, a.conforms = some false



theorem deviation {xs ys} (c : Closed xs ys) :
    ys = fill true xs ∨ (Bad ys ∧ Bad (fill false xs)) := by
  induction c with
  | nil => exact .inl rfl
  | cons a b _c ih =>
    rename_i xs ys
    change Call.Bundle.Revision.set b a :: ys = Call.Bundle.Revision.set true a :: fill true xs ∨
      Bad _ ∧ Bad (Call.Bundle.Revision.set false a :: fill false xs)
    rcases ih with h | ⟨⟨u,m,k⟩,v,n,j⟩
    · cases e : a.conforms <;> cases b <;>
        simp [Bad,Call.Bundle.Revision.set,e,h]
    · exact .inr ⟨⟨u,.tail _ m,k⟩,v,.tail _ n,j⟩

theorem lower {xs ys} (c : Closed xs ys) : ys = fill false xs ∨ Bad (fill false xs) := by
  induction c with
  | nil => exact .inl rfl
  | cons a b _c ih =>
    rename_i xs ys
    change Call.Bundle.Revision.set b a :: ys = Call.Bundle.Revision.set false a :: fill false xs ∨
      Bad (Call.Bundle.Revision.set false a :: fill false xs)
    rcases ih with h | ⟨v,n,j⟩
    · cases e : a.conforms <;> cases b <;> simp [Bad,Call.Bundle.Revision.set,e,h]
    · exact .inr ⟨v,.tail _ n,j⟩

theorem extremes (x : File) (ys) (c : Closed (leaves x) ys) :
    put x ys = edge x true ∨
    (judge (put x ys) = some false ∧ judge (edge x false) = some false) ∨
    (judge (put x ys) = none ∧ judge (edge x false) = none ∧ judge (edge x true) = none) := by
  rcases deviation c with e | ⟨a,b⟩
  · rw [e]
    exact .inl rfl
  cases h : single x
  · have absent (zs) : judge (put x zs) = none := by
      have w : single (put x zs) = false := h
      simp [judge,w]
    exact .inr (.inr ⟨absent _,absent _,absent _⟩)
  · exact .inr (.inl ⟨badPage _ h a,badPage _ h b⟩)


theorem determinedAt (x : File) : (judge (edge x true)).isSome = true ↔
    ∀ ys, Closed (leaves x) ys → (judge (put x ys)).isSome = true := by
  refine ⟨?_,fun p => p _ (witness true _)⟩
  intro h ys c
  rcases extremes x ys c with e | ⟨n,_⟩ | ⟨_,_,n⟩
  · rw [e,h]
  · rw [n]; rfl
  · rw [n] at h
    contradiction



theorem uniformAt (x : File) (b : Bool) : judge (edge x (!b)) = some b ↔
    ∀ ys, Closed (leaves x) ys → judge (put x ys) = some b := by
  refine ⟨?_,fun p => p _ (witness (!b) _)⟩
  intro h ys c
  cases b with
  | false =>
    change judge (edge x true) = some false at h
    rcases extremes x ys c with e | ⟨n,_⟩ | ⟨_,_,n⟩
    · rw [e,h]
    · exact n
    · rw [n] at h
      contradiction
  | true =>
    change judge (edge x false) = some true at h
    rcases lower c with e|w
    · rw [e]; exact h
    · have s : single (edge x false) = true := by
        cases k : single (edge x false)
        · simp [judge,k] at h
        · rfl
      rw [badPage _ s w] at h
      contradiction




abbrev Answer := Desk.Check × Option Balance

theorem two (x : File) (k : Expense) (P : Answer → Prop) :
    (P (view (edge x false) k) ∧ P (view (edge x true) k)) ↔
      ∀ ys, Closed (leaves x) ys → P (view (put x ys) k) := by
  refine ⟨?_,fun p => ⟨p _ (witness false _),p _ (witness true _)⟩⟩
  rintro ⟨a,b⟩ ys c
  rcases extremes x ys c with e | ⟨m,n⟩ | ⟨m,n,_⟩
  · rw [e]; exact b
  · rw [sameMoney x k _ _ c (witness false _) (m.trans n.symm)]; exact a
  · rw [sameMoney x k _ _ c (witness false _) (m.trans n.symm)]; exact a





structure Input where
  base : File
  group : List Call.Annexure := []
  marks : List Review.Appearance := []
  link : Evidence := .no

def select (i : Input) (b : Bool) : File :=
  if b then
    {put i.base (leaves i.base ++ i.group) with stamps := i.base.stamps ++ i.marks}
  else i.base

def Possible (i : Input) (b : Bool) (ys : List Call.Annexure) : Prop :=
  i.link.allows b = true ∧ Closed (leaves (select i b)) ys

def Every (i : Input) (P : File → Prop) : Prop :=
  (∃ b ys, Possible i b ys) ∧
  ∀ b ys, Possible i b ys → P (put (select i b) ys)

theorem inhabited_iff (i : Input) : (∃ b ys, Possible i b ys) ↔ i.link ≠ .conflict := by
  have v : (∃ b, i.link.allows b = true) ↔ i.link ≠ .conflict := by
    cases i.link <;> decide
  rw [← v]
  constructor
  · rintro ⟨b,ys,w,_⟩
    exact ⟨b,w⟩
  · rintro ⟨b,w⟩
    exact ⟨b,_,w,witness false _⟩

def both (i : Input) (f : File → Bool) :=
  i.link != .conflict && i.link.options.all fun b => f (select i b)

theorem test (i : Input) (f : File → Bool) (P : File → Prop)
    (spec : ∀ x, f x = true ↔ ∀ ys, Closed (leaves x) ys → P (put x ys)) :
    both i f = true ↔ Every i P := by
  rw [Every,inhabited_iff]
  simp only [both,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Evidence.option_iff,
    spec,Possible]
  apply and_congr_right
  intro _
  exact ⟨fun p b ys h => p b h.1 ys h.2,fun p b w ys c => p b ys ⟨w,c⟩⟩

def determined (i : Input) := both i fun x => (judge (edge x true)).isSome
def uniform (i : Input) (b : Bool) := both i fun x => judge (edge x (!b)) == some b
def written (i : Input) := both i fun x => single x && form x == some true

theorem determined_iff (i : Input) : determined i = true ↔
    Every i (fun x => (judge x).isSome = true) :=
  test i _ _ determinedAt

theorem uniform_iff (i : Input) (b : Bool) : uniform i b = true ↔
    Every i (fun x => judge x = some b) :=
  test i _ _ (fun x => (beq_iff_eq ..).trans (uniformAt x b))

theorem written_all (i : Input) : written i = true ↔
    Every i (fun x => single x = true ∧ form x = some true) := by
  apply test
  intro x
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨s,h⟩ ys c
    exact ⟨s,(fixedForm x s).mp h ys c⟩
  · intro h
    have s : single x = true := (h _ (witness true _)).1
    exact ⟨s,(fixedForm x s).mpr (fun ys c => (h ys c).2)⟩

def verify (i : Input) (k : Expense) (ok : Answer → Bool) :=
  both i fun x => ok (view (edge x false) k) && ok (view (edge x true) k)

theorem verify_iff (i : Input) (k : Expense) (ok : Answer → Bool) :
    verify i k ok = true ↔ Every i (fun x => ok (view x k) = true) :=
  test i _ _ (fun x => (Iff.of_eq (Bool.and_eq_true ..)).trans (two x k (fun a => ok a = true)))



def stable {α : Type} [DecidableEq α] (i : Input) (k : Expense)
    (read : Answer → Option α) : Option α := do
  let first := select i (i.link == .yes)
  let v ← read (view (edge first true) k)
  if verify i k (fun a => decide (read a = some v)) then some v else none

theorem stable_iff {α : Type} [DecidableEq α] (i : Input) (k : Expense)
    (read : Answer → Option α) (v : α) :
    stable i k read = some v ↔ Every i (fun x => read (view x k) = some v) := by
  have t (w : α) : verify i k (fun a => decide (read a = some w)) = true ↔
      Every i (fun x => read (view x k) = some w) := by
    rw [verify_iff]
    simp only [decide_eq_true_eq]
  let b := i.link == .yes
  constructor
  · intro h
    unfold stable at h
    cases e : read (view (edge (select i b) true) k) with
    | none =>
      change (read _ >>= _) = _ at h
      rw [e] at h
      contradiction
    | some w =>
      change (read _ >>= _) = _ at h
      rw [e] at h
      simp [Option.bind] at h
      obtain ⟨a,rfl⟩ := h
      exact (t _).mp a
  · intro h
    have u := (inhabited_iff i).mp h.1
    have allowed : i.link.allows b = true := by
      dsimp only [b]
      cases e : i.link <;> first | rfl | exact False.elim (u e)
    have e : read (view (edge (select i b) true) k) = some v :=
      h.2 b _ ⟨allowed,witness true _⟩
    unfold stable
    change (read _ >>= _) = _
    rw [e]
    simp [Option.bind,(t v).mpr h]

def together (a : Answer) : Option (Bool × Balance) := do
  let b ← a.1
  let z ← a.2
  return (b,z)

theorem joint (i : Input) (k : Expense) (b : Bool) (z : Balance) :
    stable i k together = some (b,z) ↔ Every i (fun x =>
      single x = true ∧ verdict (desk x) = some b ∧ Recourse.Inside.actual x = true ∧
      (x.complete = .yes ∧ ∀ a ∈ x.grants, a.effective = .yes ∨ a.effective = .no) ∧
      Entitled x k b z) := by
  have t (a : Answer) : together a = some (b,z) ↔ a = (some b,some z) := by
    rcases a with ⟨_|u,_|v⟩ <;> simp [together]
  rw [stable_iff]
  simp only [t,result_iff]

theorem noEmpty (i : Input) (h : i.link = .conflict) (k : Expense) (b : Bool) :
    determined i = false ∧ uniform i b = false ∧ written i = false ∧
    stable i k together = none ∧ stable i k Prod.snd = none := by
  have a {α : Type} [DecidableEq α] (read : Answer → Option α) :
      stable i k read = none := by
    cases e : stable i k read with
    | none => rfl
    | some v => exact False.elim (((inhabited_iff i).mp ((stable_iff ..).mp e).1) h)
  exact ⟨by simp [determined,both,h],by simp [uniform,both,h],by simp [written,both,h],a _,a _⟩

open Recourse.Inside (actual)
open Recourse.Inside.Copy (resolved)

def valid (x : File) := actual x = true ∧ resolved x = true

theorem paymentAt (i : Input) (k : Expense) (l : Bool) (ys) (z : Balance) :
    let x := put (select i l) ys
    settle x k = some z ↔
      valid x ∧ ∃ b, judge x = some b ∧ balance i.base k b = z := by
  intro x
  have a (b) : balance x k b = balance i.base k b := by
    dsimp only [x]
    cases l <;> rfl
  cases e : judge x <;> simp [settle,e,a,valid,and_assoc]




theorem moneyCriterion (i : Input) (k : Expense) :
    (∃ z, stable i k Prod.snd = some z) ↔
    Every i valid ∧ determined i = true ∧
      (uniform i true = true ∨ uniform i false = true ∨
        amount i.base k true = amount i.base k false) := by
  simp only [stable_iff,view,determined_iff,uniform_iff]
  constructor
  · rintro ⟨z,ex,h⟩
    have q (b ys) (c : Possible i b ys) := (paymentAt i k b ys z).mp (h b ys c)
    refine ⟨⟨ex,fun b ys c => (q b ys c).1⟩,⟨ex,?_⟩,?_⟩
    · intro b ys c
      obtain ⟨v,t,_⟩ := (q b ys c).2
      rw [t]; rfl
    · by_cases a : balance i.base k true = z
      · by_cases u : balance i.base k false = z
        · exact .inr (.inr (congrArg Balance.claim (a.trans u.symm)))
        · refine .inl ⟨ex,?_⟩
          intro b ys c
          obtain ⟨v,t,e⟩ := (q b ys c).2
          cases v
          · contradiction
          · exact t
      · refine .inr (.inl ⟨ex,?_⟩)
        intro b ys c
        obtain ⟨v,t,e⟩ := (q b ys c).2
        cases v
        · exact t
        · contradiction
  · rintro ⟨⟨ex,p⟩,⟨_,d⟩,a|a|a⟩
    · exact ⟨_,ex,fun b ys c => (paymentAt i k b ys (balance i.base k true)).mpr
        ⟨p b ys c,true,a.2 b ys c,rfl⟩⟩
    · exact ⟨_,ex,fun b ys c => (paymentAt i k b ys (balance i.base k false)).mpr
        ⟨p b ys c,false,a.2 b ys c,rfl⟩⟩
    · refine ⟨balance i.base k false,ex,fun b ys c => (paymentAt ..).mpr ⟨p b ys c,?_⟩⟩
      specialize d b ys c
      cases t : judge (put (select i b) ys) with
      | none => rw [t] at d; contradiction
      | some v =>
        exact ⟨v,rfl,by cases v <;> simp [balance,a]⟩

def held (a : Answer) := a.2.map Balance.retained

theorem retained_iff (i : Input) (k : Expense) (m : Nat) :
    stable i k held = some m ↔ stable i k Prod.snd = some ⟨units i.base - m,m⟩ := by
  rw [stable_iff,stable_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply forall_congr'
  intro ys
  apply forall_congr'
  intro _
  let x := put (select i b) ys
  change (settle x k).map Balance.retained = some m ↔
    settle x k = some ⟨units i.base - m,m⟩
  cases s : settle x k with
  | none => simp
  | some z =>
    obtain ⟨_,u,_,rfl⟩ := (paymentAt i k b ys z).mp s
    have e := split i.base k u
    simp only [Option.map,Option.some.injEq,balance,Balance.mk.injEq] at e ⊢
    omega

theorem creditCriterion (x : File) (p : 0 < units x) (h : x.issuance.term ≠ .insurance) :
    amount x .principal true = amount x .principal false ↔
      Basis x .principal false (units x) := by
  have t : amount x .principal true = units x := by
    cases e : x.issuance.term <;> simp [amount,Recourse.credit,e] <;> exact False.elim (h e)
  have lim := threshold x .principal false (units x) p
  rw [and_iff_right (Nat.le_refl _)] at lim
  rw [t,← lim]
  have u : amount x .principal false ≤ units x := Recourse.Inside.atMost ..
  omega



theorem packetCriterion (i : Input) (k : Expense) (b : Bool) (z : Balance) :
    (written i = true ∧ stable i k together = some (b,z)) ↔
    Every i (fun x => single x = true ∧ form x = some true ∧ valid x ∧
      verdict (desk x) = some b ∧ Entitled x k b z) := by
  rw [written_all,joint]
  constructor
  · rintro ⟨⟨ex,h⟩,_,q⟩
    refine ⟨ex,?_⟩
    intro l ys c
    obtain ⟨s,v,a,r,m⟩ := q l ys c
    exact ⟨s,(h l ys c).2,⟨a,(Recourse.Inside.Copy.complete _).mpr r⟩,v,m⟩
  · rintro ⟨ex,h⟩
    refine ⟨⟨ex,?_⟩,ex,?_⟩
    · intro l ys c
      exact ⟨(h l ys c).1,(h l ys c).2.1⟩
    · intro l ys c
      obtain ⟨s,_,⟨a,r⟩,v,m⟩ := h l ys c
      exact ⟨s,v,a,(Recourse.Inside.Copy.complete _).mp r,m⟩

def narrow (i : Input) (e : Evidence) := {i with link := i.link.meet e}

theorem possible_iff (i : Input) (e : Evidence) (b : Bool) (ys) :
    Possible (narrow i e) b ys ↔ Possible i b ys ∧ e.allows b = true := by
  simp [Possible,narrow,Evidence.meet_iff,select,and_assoc,and_left_comm,and_comm]



theorem refinements {α : Type} [DecidableEq α] (i : Input) (k : Expense)
    (read : Answer → Option α) (v : α) :
    stable i k read = some v ↔ i.link ≠ .conflict ∧
      ∀ b, i.link.allows b = true →
        stable (narrow i (Evidence.ofOption (some b))) k read = some v := by
  simp only [stable_iff]
  constructor
  · rintro ⟨ex,h⟩
    refine ⟨(inhabited_iff i).mp ex,?_⟩
    intro b a
    refine ⟨⟨b,_,(possible_iff ..).mpr ⟨⟨a,witness true _⟩,by cases b <;> rfl⟩⟩,?_⟩
    intro l ys c
    exact h l ys ((possible_iff ..).mp c).1
  · rintro ⟨ex,h⟩
    refine ⟨(inhabited_iff i).mpr ex,?_⟩
    intro b ys c
    exact (h b c.1).2 b ys ((possible_iff ..).mpr ⟨c,by cases b <;> rfl⟩)

theorem preserve {α : Type} [DecidableEq α] (i : Input) (k : Expense)
    (read : Answer → Option α) (v : α) (h : stable i k read = some v)
    (e : Evidence) (ex : (i.link.meet e) ≠ .conflict) :
    stable (narrow i e) k read = some v :=
  (stable_iff ..).mpr ⟨(inhabited_iff _).mpr ex,
    fun b ys c => ((stable_iff ..).mp h).2 b ys ((possible_iff ..).mp c).1⟩

end Dogma.Guarantee.PacketVerdict
