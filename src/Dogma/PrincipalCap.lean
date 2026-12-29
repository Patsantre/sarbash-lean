import Dogma.CaptionScopeAsk
import Dogma.Components



set_option autoImplicit false

namespace Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap


def under (x y : Parts) := x.capital ≤ y.capital ∧ x.interest ≤ y.interest

instance (x y : Parts) : Decidable (under x y) := by unfold under; infer_instance



inductive Split where
  | pool
  | fixed (quota : Parts)
  deriving DecidableEq, Repr




inductive Priority where
  | documented
  | capitalFirst
  | secondFirst
  deriving DecidableEq, Repr

structure Rules where
  split : Split
  debtor : Priority
  surety : Priority
  deriving DecidableEq, Repr

def Rules.order (r : Rules) : Side → Priority
  | .debtor => r.debtor
  | .surety => r.surety



structure Window where
  due : Parts
  exposed : Parts
  limitLeft : Nat
  deriving DecidableEq, Repr

def Window.secured (v : Window) := min v.limitLeft v.exposed.total
def Window.unsecured (v : Window) := v.due.total - v.secured
def Window.maxima (v : Window) :=
  plan v.limitLeft v.exposed.capital v.exposed.interest

def Window.bySide (v : Window) : Side → Parts
  | .debtor => v.due
  | .surety => v.exposed

def Window.amount (v : Window) : Side → Nat
  | .debtor => v.due.total
  | .surety => v.secured



def Window.fits (v : Window) (s : Side) (x : Parts) :=
  decide (under x (v.bySide s) ∧ x.total ≤ v.amount s)

def Window.ask (v : Window) (s : Side) (x : Parts) :=
  decide (0 < x.total) && v.fits s x

def Window.joint (v : Window) (x y : Parts) :=
  v.ask .debtor x && v.ask .surety y



def Window.collect (v : Window) (x y : Parts) :=
  v.fits .surety y && decide (x.capital + y.capital ≤ v.due.capital ∧
    x.interest + y.interest ≤ v.due.interest)

def Right (v : Window) (s : Side) (x : Parts) : Prop :=
  0 < x.total ∧ match s with
  | .debtor => under x v.due
  | .surety => under x v.exposed ∧ x.total ≤ v.limitLeft

theorem fitsD (v x) : Window.fits v .debtor x = true ↔ under x v.due := by
  simp only [Window.fits,Window.bySide,Window.amount,decide_eq_true_eq,under,Parts.total]
  omega

theorem fitsP (v y) : Window.fits v .surety y = true ↔
    under y v.exposed ∧ y.total ≤ v.limitLeft := by
  simp only [Window.fits,Window.bySide,Window.amount,Window.secured,decide_eq_true_eq,
    under,Parts.total]
  omega

theorem ask_iff (v s x) : Window.ask v s x = true ↔ Right v s x := by
  cases s <;> simp only [Window.ask,Bool.and_eq_true,decide_eq_true_eq,fitsD,fitsP,Right]

theorem joint_iff (v x y) : Window.joint v x y = true ↔
    Right v .debtor x ∧ Right v .surety y := by
  rw [Window.joint,Bool.and_eq_true,ask_iff,ask_iff]

theorem maxima_iff (v : Window) (x : Parts) :
    (x.capital,x.interest) ∈ v.maxima ↔
    under x v.exposed ∧ x.total = v.secured := by
  rw [Window.maxima,plan_iff]
  simp only [under,Window.secured,Parts.total,and_assoc]



theorem extend_iff (v : Window) (y : Parts) :
    v.ask .surety y = true ↔ 0 < y.total ∧
      ∃ q : Parts, (q.capital,q.interest) ∈ v.maxima ∧ under y q := by
  rw [ask_iff,Right]
  apply and_congr_right
  intro _
  constructor
  · intro h
    let a := min v.exposed.capital (v.secured-y.interest)
    refine ⟨⟨a,v.secured-a⟩,(maxima_iff ..).mpr ?_,?_⟩ <;>
      simp only [under,a,Window.secured,Parts.total] at * <;> omega
  rintro ⟨q,m,h⟩
  have e := (maxima_iff ..).mp m
  simp only [under,Window.secured,Parts.total] at *
  omega

theorem collect_iff (v x y) : Window.collect v x y = true ↔
    x.capital + y.capital ≤ v.due.capital ∧ x.interest + y.interest ≤ v.due.interest ∧
    under y v.exposed ∧ y.total ≤ v.limitLeft := by
  simp only [Window.collect,Bool.and_eq_true,fitsP,decide_eq_true_eq]
  exact and_comm.trans (by simp only [and_assoc])

theorem combined (v x y) (h : Window.collect v x y = true) :
    x.total + y.total ≤ v.due.total ∧ y.total ≤ v.secured := by
  have a := (collect_iff ..).mp h
  simp only [Window.secured,under,Parts.total] at *
  omega



theorem attain (v : Window) (h : under v.exposed v.due) :
    ∃ x y, v.collect x y = true ∧ x.total + y.total = v.due.total ∧
      y.total = v.secured ∧ x.total = v.unsecured := by
  obtain ⟨a,b,k⟩ := Personal.always v.limitLeft v.exposed.capital v.exposed.interest
  have m := (plan_iff ..).mp k
  refine ⟨⟨v.due.capital-a,v.due.interest-b⟩,⟨a,b⟩,?_⟩
  rw [collect_iff]
  simp only [Window.unsecured,Window.secured,under,Parts.total] at *
  omega


def ranked (a b n : Nat) : Parts :=
  let q := Components.distribute ⟨0,0,a,b⟩ n
  ⟨q.capital,q.late⟩

def respects (u x : Parts) : Priority → Bool
  | .documented => true
  | .capitalFirst => ranked u.capital u.interest x.total == x
  | .secondFirst => ranked u.interest u.capital x.total == Parts.mk x.interest x.capital

def InOrder (u x : Parts) : Priority → Prop
  | .documented => True
  | .capitalFirst => 0 < x.interest → x.capital = u.capital
  | .secondFirst => 0 < x.capital → x.interest = u.interest

theorem respects_iff {u x} (h : under x u) (k) :
    respects u x k = true ↔ InOrder u x k := by
  cases k
  · exact iff_of_true rfl trivial
  all_goals
    cases x
    simp only [respects,InOrder,ranked,Components.distribute,beq_iff_eq,
      Parts.mk.injEq,Parts.total,under] at *
    omega



def budget (f : File) :=
  ((f.cover.guaranty.totalPaymentLimit.map (· - f.cover.spent)).getD f.due.total)

def validSplit (f : File) : Split → Bool
  | .pool => true
  | .fixed q =>
    let e := Scope.keep f f.due
    decide (under q e ∧ q.total = min (budget f) e.total)

def portion (eligible used : Parts) : Split → Parts
  | .pool => eligible
  | .fixed q => ⟨min eligible.capital (q.capital-used.capital),
                 min eligible.interest (q.interest-used.interest)⟩

def view (f : File) (r : Rules) (z : State) : Window :=
  let used := credited f.columns z .surety
  ⟨left z,portion (Scope.keep f (left z)) used r.split,budget f - used.total⟩

theorem bounds (f r z) : under (view f r z).exposed (left z) := by
  cases a : r.split <;> cases b : Scope.main f <;> cases c : Scope.more f <;>
    simp [view,portion,under,Scope.keep,a,b,c] <;> omega

end Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
