import Dogma.LateProof
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Redress.Delay.Register

def advance (m : File) (c : Calendar) (e : Request) :=
  afterLetter c (context e) m.cut

def after (m : File) (c : Calendar) (xs : List Request) := xs.foldl (advance m) c

def includeOnce (o : Option Bond) (ys : List Bond) : List Bond :=
  match o with
  | none => ys
  | some b => if b ∈ ys then ys else b::ys

theorem include_iff (b o ys) : b ∈ includeOnce o ys ↔ o=some b ∨ b ∈ ys := by
  cases o with
  | none => simp [includeOnce]
  | some a =>
    by_cases h : a ∈ ys
    · simp [includeOnce,h]; exact fun eq => eq ▸ h
    simp [includeOnce,h,eq_comm]

def claims (m : File) (c : Calendar) : List Request → List Bond
  | [] => []
  | e::xs => includeOnce (due c m e) (claims m (advance m c e) xs)

def Supported (m : File) (c : Calendar) (xs : List Request) (b : Bond) :=
  ∃ before e rest, xs=before++e::rest ∧ Supports (after m c before) m e b

theorem claims_iff (m c xs b) : b ∈ claims m c xs ↔ Supported m c xs b := by
  induction xs generalizing c with
  | nil =>
    constructor
    · simp [claims]
    rintro ⟨before,e,rest,k,_⟩
    cases before <;> contradiction
  | cons a xs ih =>
    rw [claims,include_iff,due_iff,ih]
    constructor
    · rintro (h|⟨before,e,rest,rfl,g⟩)
      · exact ⟨[],a,xs,rfl,h⟩
      · exact ⟨a::before,e,rest,rfl,g⟩
    rintro ⟨before,e,rest,h,g⟩
    cases before with
    | nil =>
      cases h
      exact .inl g
    | cons t ts =>
      obtain ⟨rfl,k⟩ := List.cons.inj h
      exact .inr ⟨ts,e,rest,k,g⟩

theorem sameKey (m c c' xs ys b b') (p : b ∈ claims m c xs) (q : b' ∈ claims m c' ys)
    (h : b.key=b'.key) : b=b' := by
  obtain ⟨_,e,_,_,g⟩ := (claims_iff ..).mp p
  obtain ⟨_,f,_,_,j⟩ := (claims_iff ..).mp q
  have u := (due_iff ..).mpr g
  have v := (due_iff ..).mpr j
  have x := (reference _ _ _ _ u).1
  have y := (reference _ _ _ _ v).1
  rw [h] at x
  exact (fixed _ _ _ _ _ _ _ u v (x.trans y.symm)).1

theorem noRepeat (m c xs) : EventKeys.Unique ((claims m c xs).map Bond.key) := by
  induction xs generalizing c with
  | nil => exact .nil
  | cons e xs ih =>
    let ys := claims m (advance m c e) xs
    have tail := ih (advance m c e)
    rw [claims]
    cases q : due c m e with
    | none => exact tail
    | some b =>
      by_cases old : b ∈ ys
      · change EventKeys.Unique ((if b ∈ ys then ys else b::ys).map Bond.key)
        rw [if_pos old]; exact tail
      change EventKeys.Unique ((if b ∈ ys then ys else b::ys).map Bond.key)
      rw [if_neg old,List.map_cons]
      refine .add ?_ tail
      intro k
      obtain ⟨a,memb,same⟩ := List.mem_map.mp k
      have here : b ∈ claims m c (e::xs) := by rw [claims,include_iff]; exact .inl q
      exact old ((sameKey _ _ _ _ _ _ _ memb here same) ▸ memb)

def visible (m : File) (xs : List Request) := xs.filter (fun e => e.time.through m.cut)
def report (m : File) (c : Calendar) (xs : List Request) :=
  let es := visible m xs
  if Trace.ordered es then some (after m c es,claims m c es) else none

theorem report_iff (m c xs y bs) : report m c xs=some (y,bs) ↔
    Trace.Admissible (visible m xs) ∧ after m c (visible m xs)=y ∧
    claims m c (visible m xs)=bs := by
  simp [report,Trace.ordered_iff,and_assoc]

theorem oneDocument (m c xs y bs) (h : report m c xs=some (y,bs))
    (e f : Request) (p : e ∈ visible m xs) (q : f ∈ visible m xs) (eq : e.uid=f.uid) :
    e=f := Trace.unique_id ((report_iff ..).mp h).1 p q eq

theorem complete (m c xs y bs b) (h : report m c xs=some (y,bs)) :
    b ∈ bs ↔ Supported m c (visible m xs) b := by
  rw [← ((report_iff ..).mp h).2.2,claims_iff]

theorem single (m c xs y bs) (h : report m c xs=some (y,bs)) :
    EventKeys.Unique (bs.map Bond.key) := by
  rw [← ((report_iff ..).mp h).2.2]
  exact noRepeat ..

theorem notReopened (m c xs i t) (h : openAt (after m c xs) i t=true) :
    openAt c i t=true := by
  induction xs generalizing c with
  | nil => exact h
  | cons e xs ih =>
    have r := ih (advance m c e) h
    unfold advance afterLetter at r
    split at r
    · next u =>
      obtain ⟨_,y,g,_⟩ := (used_iff ..).mp u
      rw [g] at r
      exact ((remaining ..).mp r).1
    exact r
end Dogma.Redress.Delay.Register
