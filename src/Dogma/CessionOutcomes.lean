import Dogma.CessionPriorNotice



set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Cession.Mail.Outcomes

structure Credit where
  source : Item Delivery
  recognized : Nat
  deriving DecidableEq, Repr

structure Book where
  state : State
  log : List Credit := []
  deriving DecidableEq, Repr

def append (u : Book) (w : Item Delivery) (s : State) :=
  Book.mk s (u.log ++ [⟨w,u.state.current.b.units-s.current.b.units⟩])

def stage (b k : Box) (u : Book) (x : Item Action) : Option Book :=
  match x.what with
  | .pass .. => (next b u.state x).map fun s => {u with state:=s}
  | .pay d =>
    let w := Item.mk x.uid x.deal x.time d
    if x.deal != u.state.current.b.deal || !datesIn b x.time u.state.history then none
    else some (append u w (consume k u.state w))

theorem receipt (b k u i a t d z) (h : stage b k u ⟨i,a,t,.pay d⟩=some z) :
    let w := Item.mk i a t d
    a=u.state.current.b.deal ∧ (∀ m∈u.state.history,ConsistentDates b m t) ∧
      z.state=consume k u.state w ∧ z.log=u.log++[⟨w,discharge k u.state w⟩] := by
  dsimp only [stage] at h ⊢
  split at h
  · contradiction
  next f =>
    simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true',not_or] at f
    have a' : a=u.state.current.b.deal := by simpa using f.1
    cases h
    have l : discharge k u.state ⟨i,a,t,d⟩≤u.state.current.b.units := by
      unfold discharge;split <;> omega
    have y : u.state.current.b.units-(u.state.current.b.units-discharge k u.state ⟨i,a,t,d⟩)=
        discharge k u.state ⟨i,a,t,d⟩ := by omega
    refine ⟨a',(chainDates ..).mp (by simpa using f.2),rfl,?_⟩
    simp only [append,consume,y]

theorem equivalent (b k l u x)
    (h : last k x.time u.state.history=last l x.time u.state.history) :
    stage b k u x=stage b l u x := by
  cases x with
  | mk i d t a =>
    cases a <;> simp only [stage,consume,discharge,addressee,target,h]

def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x::distinct xs

theorem retains {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    y∈distinct xs ↔ y∈xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distinct]
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,by rintro (rfl|m) <;> assumption⟩
    · simp [ih]

def choices (b : Box) (u : Book) (x : Item Action) :=
  let ms := none::u.state.history.map some
  distinct (ms.map fun m => stage b (sample b x.time m) u x)

theorem represents (b u x z) : z∈choices b u x ↔
    ∃ k,Permitted b k x.time ∧ stage b k u x=z := by
  rw [choices]
  simp only [retains,List.mem_map]
  constructor
  · rintro ⟨m,_,rfl⟩
    exact ⟨_,trialAllowed _ _ _,rfl⟩
  · rintro ⟨k,p,rfl⟩
    obtain ⟨h,y⟩ := trialComplete b k x.time u.state.history p
    refine ⟨last k x.time u.state.history,?_,equivalent b _ _ u x y⟩
    rcases h with h|⟨m,i,h⟩
    · rw [h];exact .head _
    rw [h];exact .tail _ (List.mem_map_of_mem _ i)

theorem itself (b t) : Permitted b b t := by
  intro m
  refine ⟨?_,id⟩
  intro r
  obtain ⟨l,i,h⟩ := List.any_eq_true.mp r
  exact List.any_eq_true.mpr ⟨l,i,((Bool.and_eq_true ..).mp h).1⟩

end Dogma.Cession.Mail.Outcomes
