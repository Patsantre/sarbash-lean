import Dogma.PrincipalCapClaims





set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts
open Promise.Portfolio (within check)

structure Sum3 where
  price : Nat
  interest : Nat
  damages : Nat
  deriving DecidableEq, Repr

namespace Sum3
def amount (x : Sum3) := x.price + x.interest + x.damages
def vector (x : Sum3) := [x.price,x.interest,0,x.damages,0]
def sub (x y : Sum3) : Sum3 :=
  ⟨x.price-y.price,x.interest-y.interest,x.damages-y.damages⟩
def add (x y : Sum3) : Sum3 :=
  ⟨x.price+y.price,x.interest+y.interest,x.damages+y.damages⟩
def zero : Sum3 := ⟨0,0,0⟩
def Under (x y : Sum3) := x.price ≤ y.price ∧ x.interest ≤ y.interest ∧ x.damages ≤ y.damages

theorem size (x : Sum3) : Promise.Portfolio.total x.vector = x.amount := by
  simp [Promise.Portfolio.total,vector,amount,Nat.add_assoc]

theorem under_iff (x y : Sum3) : within x.vector y.vector = true ↔ x.Under y := by
  simp [within,vector,Under,and_assoc]

theorem sub_add (x y : Sum3) (h : y.Under x) : (x.sub y).add y = x := by
  cases x
  simp only [Under,sub,add,Sum3.mk.injEq] at *
  omega
end Sum3

structure Window where
  due : Sum3
  exposed : Sum3
  free : Nat
  deriving DecidableEq, Repr

namespace Window
def Valid (v : Window) := v.exposed.Under v.due
def secured (v : Window) := min v.free v.exposed.amount
def unsecured (v : Window) := v.due.amount - v.secured
def maximum (v : Window) : Side → Nat
  | .debtor => v.due.amount
  | .surety => v.secured

def fits (v : Window) (s : Side) (x : Sum3) :=
  within x.vector v.due.vector &&
    (s == .debtor || (within x.vector v.exposed.vector && decide (x.amount ≤ v.free)))

def ask (v : Window) (s : Side) (x : Sum3) := decide (0 < x.amount) && v.fits s x
def joint (v : Window) (x y : Sum3) := v.ask .debtor x && v.ask .surety y
def collect (v : Window) (x y : Sum3) :=
  within (x.add y).vector v.due.vector && v.fits .surety y
def maximal (v : Window) (x : Sum3) := check v.free v.exposed.vector x.vector


def post (v : Window) (s : Side) (x : Sum3) : Window :=
  ⟨v.due.sub x,v.exposed.sub x,if s = .surety then v.free - x.amount else v.free⟩

def Right (v : Window) (s : Side) (x : Sum3) : Prop :=
  0 < x.amount ∧ x.Under v.due ∧ (s = .surety → x.Under v.exposed ∧ x.amount ≤ v.free)

theorem fits_iff (v s x) : fits v s x = true ↔ x.Under v.due ∧
    (s = .surety → x.Under v.exposed ∧ x.amount ≤ v.free) := by
  cases s <;> simp [fits,Sum3.under_iff]

theorem ask_iff (v s x) : ask v s x = true ↔ Right v s x := by
  simp only [ask,Right,Bool.and_eq_true,decide_eq_true_eq,fits_iff]

theorem joint_iff (v x y) : joint v x y = true ↔ Right v .debtor x ∧ Right v .surety y := by
  rw [joint,Bool.and_eq_true,ask_iff,ask_iff]

theorem collect_iff (v x y) : collect v x y = true ↔
    x.price + y.price ≤ v.due.price ∧ x.interest + y.interest ≤ v.due.interest ∧
    x.damages + y.damages ≤ v.due.damages ∧ y.Under v.exposed ∧ y.amount ≤ v.free := by
  simp [collect,Sum3.under_iff,fits_iff,Sum3.add,Sum3.Under]
  omega

theorem gap {v x y} (h : joint v x y = true) : collect v x y = false ↔
    v.due.price < x.price + y.price ∨ v.due.interest < x.interest + y.interest ∨
    v.due.damages < x.damages + y.damages := by
  have a := ((joint_iff ..).mp h).2.2.2 rfl
  rw [Bool.eq_false_iff,Ne,collect_iff]
  simp only [a.1,a.2,and_true]
  omega

theorem maximal_iff (v x) : maximal v x = true ↔
    x.Under v.exposed ∧ x.amount = v.secured := by
  simp only [maximal,check,Bool.and_eq_true,Sum3.under_iff,beq_iff_eq,Sum3.size,secured]



theorem complete {v : Window} (h : v.Valid) (x) :
    v.fits .surety x = true ↔ ∃ y, v.maximal y = true ∧ x.Under y := by
  rw [fits_iff]
  constructor
  · intro k
    obtain ⟨hx,hcap⟩ := k.2 rfl
    let a := min v.exposed.price (v.secured - x.interest - x.damages)
    let b := min v.exposed.interest (v.secured - a - x.damages)
    refine ⟨⟨a,b,v.secured-a-b⟩,(maximal_iff ..).mpr ?_,?_⟩ <;>
      simp only [a,b,secured,Sum3.Under,Sum3.amount] at hx hcap ⊢ <;> omega
  rintro ⟨y,m,u⟩
  have k := (maximal_iff ..).mp m
  simp only [Valid,secured,Sum3.Under,Sum3.amount] at h k u ⊢
  omega

theorem bounded {v x y} (h : collect v x y = true) :
    x.amount + y.amount ≤ v.due.amount ∧ y.amount ≤ v.secured := by
  have k := (collect_iff ..).mp h
  simp only [secured,Sum3.Under,Sum3.amount] at k ⊢
  omega

theorem attain {v : Window} (h : v.Valid) :
    ∃ x y, v.collect x y = true ∧ x.add y = v.due ∧
      x.amount = v.unsecured ∧ y.amount = v.secured := by
  obtain ⟨y,k,_⟩ := (complete h Sum3.zero).mp (by simp [fits_iff,Sum3.zero,Sum3.Under,Sum3.amount])
  have m := (maximal_iff ..).mp k
  have le : y.Under v.due := ((fits_iff ..).mp ((complete h y).mpr
    ⟨y,k,by simp [Sum3.Under]⟩)).1
  refine ⟨v.due.sub y,y,?_,Sum3.sub_add _ _ le,?_,m.2⟩
  · rw [collect_iff]
    simp only [Sum3.sub,Sum3.Under,secured] at m le ⊢
    omega
  simp only [unsecured,Sum3.sub,Sum3.amount,Sum3.Under] at le m ⊢
  omega

theorem preserved {v : Window} (h : v.Valid) (s x) : (v.post s x).Valid := by
  simp only [Valid,post,Sum3.sub,Sum3.Under] at h ⊢
  omega



def WholeLines (v : Window) :=
  (v.exposed.price = 0 ∨ v.exposed.price = v.due.price) ∧
  (v.exposed.interest = 0 ∨ v.exposed.interest = v.due.interest) ∧
  (v.exposed.damages = 0 ∨ v.exposed.damages = v.due.damages)

theorem linesPost {v : Window} (h : v.WholeLines) (s x) : (v.post s x).WholeLines := by
  simp only [WholeLines,post,Sum3.sub] at *
  omega

theorem orders {v : Window} (h : v.WholeLines) (x y) :
    ((v.fits .debtor x = true ∧ (v.post .debtor x).fits .surety y = true) ↔
      v.collect x y = true) ∧
    ((v.fits .surety y = true ∧ (v.post .surety y).fits .debtor x = true) ↔
      v.collect x y = true) := by

  have line (a e i j : Nat) (k : e = 0 ∨ e = a) :
      j ≤ e - i ↔ j ≤ e ∧ j ≤ a - i := by omega
  simp [fits_iff,collect_iff,post,Sum3.sub,Sum3.Under,line _ _ _ _ h.1,
    line _ _ _ _ h.2.1,line _ _ _ _ h.2.2]
  omega

theorem debtorFirst {v x} (full : v.exposed = v.due) (h : fits v .debtor x = true) :
    (v.post .debtor x).free = v.free ∧
    (v.post .debtor x).unsecured = v.unsecured - x.amount ∧
    (v.post .debtor x).secured = v.secured - (x.amount - v.unsecured) := by
  have u := ((fits_iff ..).mp h).1
  simp [post,full,unsecured,secured,Sum3.sub,Sum3.Under,Sum3.amount] at u ⊢
  omega

theorem suretyFirst {v x} (h : fits v .surety x = true) :
    (v.post .surety x).free + x.amount = v.free ∧
    (v.post .surety x).unsecured = v.unsecured ∧
    (v.post .surety x).secured + x.amount = v.secured := by
  obtain ⟨a,k⟩ := (fits_iff ..).mp h
  have b := k rfl
  simp [post,unsecured,secured,Sum3.sub,Sum3.Under,Sum3.amount] at a b ⊢
  omega

end Window
end Dogma.Personal.Routes.JointPrincipal.Caption.SuretyThreeParts
