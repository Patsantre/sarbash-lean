import Dogma.MovedAccrualDefence



set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.Funds

structure Balance where
  due : Nat
  cover : Nat
  deriving Repr, DecidableEq

structure Line where
  payment : Item Delivery
  bySurety : Bool
  used : Nat
  excess : Nat
  remaining : Balance
  deriving Repr, DecidableEq

def post (p : Person) (s : Balance) (e : Item Delivery) : Line :=
  let surety := e.what.giver == p
  let u := min e.what.units (if surety then min s.due s.cover else s.due)
  let n := s.due - u
  ⟨e,surety,u,e.what.units-u,⟨n,min n (if surety then s.cover-u else s.cover)⟩⟩

def Proper (p : Person) (s : Balance) (e : Item Delivery) (l : Line) :=
  e = l.payment ∧ (l.bySurety = true ↔ e.what.giver = p) ∧
    l.used + l.excess = e.what.units ∧ l.used + l.remaining.due = s.due ∧
    l.remaining.cover ≤ l.remaining.due ∧
    (if l.bySurety then
       l.remaining.cover + l.used = s.cover ∧
       (l.excess = 0 ∨ l.remaining.cover = 0)
     else
       l.remaining.cover ≤ s.cover ∧
       (l.remaining.cover = s.cover ∨ l.remaining.cover = l.remaining.due) ∧
       (l.excess = 0 ∨ l.remaining.due = 0))

theorem post_iff (p s e l) (safe : s.cover ≤ s.due) :
    post p s e = l ↔ Proper p s e l := by
  cases l with
  | mk w g u v z =>
    cases z with
    | mk a b =>
      by_cases h : e.what.giver = p <;> cases g <;>
        simp [post,Proper,h] <;> intro _ <;> omega

def applyAll (p : Person) (s : Balance) : List (Item Delivery) → List Line × Balance
  | [] => ([],s)
  | e::es =>
    let l := post p s e
    let y := applyAll p l.remaining es
    (l::y.1,y.2)

inductive Posted (p : Person) :
    Balance → List (Item Delivery) → List Line → Balance → Prop
  | done {s} : Posted p s [] [] s
  | cons {s e es l ls z} :
    Proper p s e l → Posted p l.remaining es ls z → Posted p s (e::es) (l::ls) z

theorem tape_iff (p s es ls z) (safe : s.cover ≤ s.due) :
    applyAll p s es = (ls,z) ↔ Posted p s es ls z := by
  constructor
  · induction es generalizing ls z s with
    | nil =>
      intro h
      cases h
      exact .done
    | cons e es ih =>
      specialize ih (post p s e).remaining
      have u := (post_iff p s e _ safe).mp rfl
      cases c : applyAll p (post p s e).remaining es with
      | mk xs t =>
        intro h
        simp only [applyAll,c,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .cons u (ih xs t u.2.2.2.2.1 c)
  · intro h
    induction h with
    | done => rfl
    | @cons s e es l ls z u _ ih =>
      have q := (post_iff _ _ _ _ safe).mpr u
      simp only [applyAll,q,ih u.2.2.2.2.1]

def sum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + sum f as

def sure (l : Line) := if l.bySurety then l.used else 0

theorem total {p s es ls z} (a : Posted p s es ls z) (safe : s.cover ≤ s.due) :
    ls.map Line.payment = es ∧ z.cover ≤ z.due ∧
    sum Line.used ls + z.due = s.due ∧
    sum Line.used ls + sum Line.excess ls = sum (fun e => e.what.units) es ∧
    sum sure ls + z.cover ≤ s.cover := by
  induction a with
  | done => simp [safe,sum]
  | @cons s e es l ls z u _ ih =>
    obtain ⟨w,m,t,y,n⟩ := ih u.2.2.2.2.1
    obtain ⟨rfl,_,d,b,_,g⟩ := u
    simp only [List.map,w,sum,List.cons.injEq,true_and]
    refine ⟨m,by omega,by omega,?_⟩
    have budget : sure l + l.remaining.cover ≤ s.cover := by
      cases c : l.bySurety <;> simp [sure,c] at g ⊢ <;> omega
    omega

theorem closes {p s e l} (pr : Proper p s e l) (debtor : e.what.giver ≠ p)
    (full : s.due ≤ e.what.units) : l.remaining = ⟨0,0⟩ := by
  obtain ⟨_,h,a,b,c,d⟩ := pr
  rw [if_neg (fun k => debtor (h.mp k))] at d
  cases y : l.remaining with
  | mk n u =>
    rw [y] at b c d
    simp only at b c d
    congr <;> omega

end Dogma.Cession.MovedAccrual.Funds
