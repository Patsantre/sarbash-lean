import Dogma.CessionOutcomes
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Mail.Outcomes



def options (b : Box) (u : Option Book) (x : Item Action) :=
  match u with
  | none => [none]
  | some h => choices b h x

def walk (b : Box) : Option Book → List (Item Action) → List (Option Book)
  | u,[] => [u]
  | u,x::xs => (options b u x).bind fun h => walk b h xs

def atDate (t : Moment) (xs : List (Item Action)) :=
  xs.filter (fun x => x.time.through t)

def initial (r : Right) := some (Book.mk (beginAt r) [])
def alternatives (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) :=
  let es := atDate t xs
  if Trace.ordered es then walk b (initial r) es else []

abbrev Schedule := Moment → Box
def Consistent (b : Box) (p : Schedule) := ∀ t,Permitted b (p t) t

def play (b : Box) (p : Schedule) : Option Book → List (Item Action) → Option Book
  | u,[] => u
  | u,x::xs => play b p (u.bind fun h => stage b (p x.time) h x) xs

theorem constant (b) : Consistent b (fun _ => b) := fun t => itself b t

theorem values (b u x z) : z∈options b u x ↔
    ∃ k,Permitted b k x.time ∧ (u.bind fun h => stage b k h x)=z := by
  cases u with
  | some u => exact represents b u x z
  | none =>
    simp only [options,List.mem_cons,List.not_mem_nil,or_false,Option.bind]
    exact ⟨fun h => ⟨b,itself _ _,h.symm⟩,fun ⟨_,_,v⟩ => v.symm⟩

theorem anyOrder (b p u xs) (h : Consistent b p) : play b p u xs ∈ walk b u xs := by
  induction xs generalizing u with
  | nil => simp [walk,play]
  | cons x xs ih =>
    exact Joint.collect.mpr ⟨_,(values ..).mpr ⟨_,h x.time,rfl⟩,ih _⟩

theorem agreeAt (b p q u xs) (a : ∀ x∈xs,p x.time=q x.time) :
    play b p u xs=play b q u xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [play,a x (.head _)]
    exact ih _ (fun y m => a y (.tail _ m))

theorem together (b u xs z) (o : Trace.Admissible xs) :
    z∈walk b u xs ↔ ∃ p,Consistent b p ∧ play b p u xs=z := by
  refine ⟨?_,by rintro ⟨p,a,rfl⟩; exact anyOrder _ _ _ _ a⟩
  induction o generalizing u with
  | nil =>
    intro h
    simp [walk] at h
    exact ⟨_,constant b,h.symm⟩
  | cons x xs _ sep ih =>
    intro h
    obtain ⟨y,e,j⟩ := Joint.collect.mp h
    obtain ⟨k,pk,rfl⟩ := (values ..).mp e
    obtain ⟨p,g,v⟩ := ih _ j
    let q : Schedule := fun t => if t=x.time then k else p t
    have cq : Consistent b q := by
      intro t
      by_cases a : t=x.time
      · subst t;simpa [q] using pk
      simpa [q,a] using g t
    have l : q x.time=k := by simp [q]
    refine ⟨q,cq,?_⟩
    simp only [play,l]
    apply Eq.trans _ v
    apply agreeAt
    intro y m
    have a := (sep y m).2
    have d : y.time≠x.time := by intro e;rw [e] at a;omega
    simp [q,d]

theorem reachable (r b t xs z) : z∈alternatives r b t xs ↔
    Trace.Admissible (atDate t xs) ∧ ∃ p,Consistent b p ∧ play b p (initial r) (atDate t xs)=z := by
  by_cases w : Trace.Admissible (atDate t xs)
  · simp [alternatives,Trace.ordered_iff,w,together _ _ _ _ w]
  · simp [alternatives,Trace.ordered_iff,w]

end Dogma.Cession.Mail.Outcomes
