import Dogma.CaptionScopeLedger


set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Routes.JointPrincipal.Caption.Scope
open Tape

def limit (f : File) (z : State) : Side → Parts
  | .debtor => left z
  | .surety => keep f (left z)

def step (f : File) (z : State) (d : Doc) :=
  if permitted f d then move z d else none

def May (f : File) (z : State) (s : Side) (x : Parts) :=
  ∃ d w, DemandOn (bond f s) d x ∧ step f z (.ask s d x)=some w

def Both (f : File) (z : State) (x y : Parts) :=
  ∃ d p, DemandOn (bond f .debtor) d x ∧ DemandOn (bond f .surety) p y ∧
    step f z (.both d x p y)=some z

theorem one {f z} (h : Covered z) (s d x w) :
    step f z (.ask s d x)=some w ↔
    x.capital ≤ (limit f z s).capital ∧ x.interest ≤ (limit f z s).interest ∧ w=z := by
  have u (k) : step f z k=some w ↔ Supported f (againstP k) ∧ move z k=some w := by
    cases g : permitted f k <;> simp [step,g,←permitted_iff]
  rw [u,single h]
  cases s
  · simp [againstP,Supported,limit,Fits,and_assoc]
  by_cases e : w = z
  · cases a : main f <;> cases b : more f <;>
      simp [limit,keep,a,b,Supported,againstP,Fits,e] <;> omega
  simp [e]

theorem choose {f t es z} (h : evaluate f t es=some z) (s x) :
    May f z s x ↔ 0<x.total ∧ x.capital ≤ (limit f z s).capital ∧
      x.interest ≤ (limit f z s).interest := by
  constructor
  · rintro ⟨d,w,⟨_,_,_,_,q,pos⟩,r⟩
    obtain ⟨a,b,_⟩ := (one (covered h) ..).mp r
    exact ⟨q ▸ pos,a,b⟩
  rintro ⟨pos,r,u⟩
  have doc : DemandOn (bond f s) (writ f.columns s x) x := by
    obtain ⟨j,_⟩ := (titles f ((evaluate_iff ..).mp h).1.opening).2.2.2.2 s
    cases s <;> exact ⟨rfl,rfl,rfl,j,rfl,pos⟩
  exact ⟨_,z,doc,(one (covered h) ..).mpr ⟨r,u,rfl⟩⟩

theorem bothWays {f z} (h : Covered z) (d x p y w) :
    (step f z (.both d x p y)=some w ↔
      ∃ u, step f z (.ask .debtor d x)=some u ∧ step f u (.ask .surety p y)=some w) ∧
    (step f z (.both d x p y)=some w ↔
      ∃ u, step f z (.ask .surety p y)=some u ∧ step f u (.ask .debtor d x)=some w) := by
  have ok : permitted f (.ask .debtor d x)=true := (permitted_iff ..).mpr (by simp [Supported,againstP])
  have shared : permitted f (.both d x p y)=permitted f (.ask .surety p y) := rfl
  cases e : permitted f (.ask .surety p y) with
  | false => simp [step,shared,e,ok]
  | true => simp only [step,shared,e,ok,if_true];exact orders h ..

theorem jointChoice {f t es z} (h : evaluate f t es=some z) (x y) :
    Both f z x y ↔ May f z .debtor x ∧ May f z .surety y := by
  constructor
  · rintro ⟨d,p,a,b,k⟩
    obtain ⟨u,i,j⟩ := ((bothWays (covered h) ..).1).mp k
    have same := ((one (covered h) ..).mp i).2.2
    subst u
    exact ⟨⟨d,z,a,i⟩,p,z,b,j⟩
  rintro ⟨⟨d,u,a,k⟩,⟨p,w,b,l⟩⟩
  have same := ((one (covered h) ..).mp k).2.2
  have also := ((one (covered h) ..).mp l).2.2
  subst u;subst w
  exact ⟨d,p,a,b,((bothWays (covered h) ..).1).mpr ⟨z,k,l⟩⟩

theorem noneLeft {f t es z} (h : evaluate f t es=some z) (s) :
    (¬ ∃ x, May f z s x) ↔ (limit f z s).total=0 := by
  rw [show (∃ x, May f z s x) ↔ 0 < (limit f z s).total from by
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨a,b,c⟩ := (choose h ..).mp k
      simp only [Parts.total] at a ⊢
      omega
    intro p
    exact ⟨_,(choose h _ _).mpr ⟨p,Nat.le_refl _,Nat.le_refl _⟩⟩]
  omega



def ask (f : File) (t : Moment) (es : List Named) (s : Side) (x : Parts) : Option Bool :=
  (evaluate f t es).bind fun z =>
    if f.cover.guaranty.activeOn t.day then
      some (decide (0 < x.total ∧ x.capital ≤ (limit f z s).capital ∧
        x.interest ≤ (limit f z s).interest))
    else none

theorem ask_iff (f t es s x b) : ask f t es s x = some b ↔
    ∃ z, Allowed f t es z ∧ f.cover.guaranty.activeOn t.day=true ∧
      (May f z s x ↔ b=true) := by
  simp only [ask,Option.bind_eq_some,←evaluate_iff]
  apply exists_congr
  intro z
  apply and_congr_right
  intro k
  rw [choose k]
  have truth (a : Bool) : a=b ↔ (a=true ↔ b=true) := by cases a <;> cases b <;> decide
  cases f.cover.guaranty.activeOn t.day
  · simp
  simp only [if_true,Option.some.injEq,true_and]
  rw [truth,decide_eq_true_eq]

end Dogma.Personal.Routes.JointPrincipal.Caption.Scope
