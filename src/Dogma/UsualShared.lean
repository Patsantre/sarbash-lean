import Dogma.UsualStudy




set_option autoImplicit false
namespace Dogma.Usual.Shared
abbrev KeyOf := Case → Deal × Key
def bySource : KeyOf := fun x => (x.debt.deal,x.debt.source)

def found (g : KeyOf) (xs : List Case) (k : Deal × Key) (b : Bool) :=
  xs.any fun x => g x == k && direct x == some b

def knownAt (g : KeyOf) (xs : List Case) (k : Deal × Key) : Option Bool :=
  if found g xs k true then some true else if found g xs k false then some false else none

def agrees (g : KeyOf) (xs : List Case) :=
  xs.all fun x => (direct x).all fun b => knownAt g xs (g x)==some b

def SameEvidence (g : KeyOf) (xs : List Case) :=
  ∀ x ∈ xs, ∀ b, direct x=some b → knownAt g xs (g x)=some b

def Complete (g : KeyOf) (xs : List Case) (p : Case → Bool) :=
  completion xs direct p ∧ ∀ x ∈ xs, ∀ y ∈ xs, g x=g y → p x=p y

theorem found_iff (g xs k b) : found g xs k b=true ↔
    ∃ x ∈ xs, g x=k ∧ direct x=some b := by
  simp [found,List.any_eq_true]

theorem agrees_iff (g xs) : agrees g xs=true ↔ SameEvidence g xs := by
  simp only [agrees,SameEvidence,List.all_eq_true]
  apply forall_congr'; intro x
  apply forall_congr'; intro _
  cases direct x <;> simp [Option.all]

theorem source {g xs k b} (h : knownAt g xs k=some b) : ∃ x ∈ xs, g x=k ∧ direct x=some b := by
  unfold knownAt at h
  split at h
  · next w => cases h; exact (found_iff ..).mp w
  · split at h
    · next w => cases h; exact (found_iff ..).mp w
    · contradiction

theorem fills {g xs} (h : SameEvidence g xs) (c : Bool) :
    Complete g xs (fill (fun x => knownAt g xs (g x)) c) :=
  ⟨fun x m b e => by simp [fill,h x m b e],
   fun x _ y _ q => by simp [fill,q]⟩

theorem projects {g xs p} (h : Complete g xs p) :
    completion xs (fun x => knownAt g xs (g x)) p := by
  intro x m b a
  obtain ⟨y,i,k,o⟩ := source a
  exact (h.2 x m y i k.symm).trans (h.1 y i b o)

theorem possible (g xs) :
    agrees g xs=true ↔ ∃ p, Complete g xs p := by
  rw [agrees_iff]
  constructor
  · intro h
    exact ⟨_,fills h true⟩
  · rintro ⟨p,h⟩ x i b e
    have f := (found_iff g xs (g x) b).mpr ⟨x,i,rfl,e⟩
    cases k : knownAt g xs (g x) with
    | none =>
      cases b <;> simp [knownAt,f] at k <;> split at k <;> contradiction
    | some a =>
      have z := projects h x i a k
      rw [←z,h.1 x i b e]

def answers (g : KeyOf) (xs : List Case) :=
  assess xs (fun x => knownAt g xs (g x))

theorem answers_iff {g xs} (h : SameEvidence g xs) (b : Bool) :
    endorses (answers g xs) b ↔ xs≠[] ∧ ∃ p, Complete g xs p ∧ greater xs p=b := by
  cases xs with
  | nil => simp [answers,assess,endorses,List.isEmpty]
  | cons x xs =>
    constructor
    · rintro ⟨q,e,y⟩
      change some (estimate (x::xs) (fun a => knownAt g (x::xs) (g a)))=some q at e
      cases e
      obtain ⟨c,_,eq⟩ := (Evidence.conclude_iff ..).mp y
      exact ⟨by simp,_,fills h c,eq⟩
    · rintro ⟨ne,p,a,t⟩
      exact (allowed _ _ _).mpr ⟨ne,p,projects a,t⟩

end Dogma.Usual.Shared
