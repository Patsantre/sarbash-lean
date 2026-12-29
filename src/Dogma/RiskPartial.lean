import Dogma.IndemnityRate





set_option autoImplicit false
namespace Dogma.Indemnify.Title.Partial




def ceiling (loss cap : Nat) (s : State) (side : Side) :=
  if side=.coverage then min loss (cap+s.toVictim) else loss

def limit (f : File) (cap : Nat) (s : State) (e : Item Delivery) :=
  ceiling f.damage.gross cap s (addressee f f.damage.gross e)

def applyOne (f : File) (p : Extent) (cap : Nat) (s : State) (e : Item Delivery) :=
  step f p (limit f cap s e) s e

theorem amountPaid (f n s e) (h : addressee f f.damage.gross e=.coverage) :
    credit (limit f n s e) s e =
      min (min (f.damage.gross-s.recovery) (n-s.covered)) e.what.units := by
  simp only [credit,limit,h,ceiling,if_true,State.recovery];omega

theorem withinLimit (f p n s e) (g : s.recovery≤f.damage.gross) (h : s.covered≤n) :
    let z := applyOne f p n s e
    z.account=s.account ∧ z.recovery≤f.damage.gross ∧ z.covered≤n ∧ z.given=s.given+e.what.units := by
  let m := limit f n s e
  have hi : s.recovery≤m ∧ m≤f.damage.gross := by
    simp only [m,limit,ceiling,State.recovery] at *
    split <;> omega
  have k : addressee f m e=addressee f f.damage.gross e := rfl
  have b : (step f p m s e).covered≤n := by
    rw [step,k]
    cases a : addressee f f.damage.gross e <;> simp only [book]
    all_goals first | exact h | (simp [m,limit,a,ceiling,State.recovery]; omega)
  have t := invariant s m e.what.units (moved f p m s e) (addressee f m e) (bound ..) hi.1
  exact ⟨t.1,Nat.le_trans t.2.1 hi.2,b,t.2.2.1⟩

def walk (f p n s es) := List.foldl (applyOne f p n) s es

theorem throughList (f p n s es) (g : s.recovery≤f.damage.gross) (h : s.covered≤n) :
    let z := walk f p n s es
    z.account=s.account ∧ z.recovery≤f.damage.gross ∧ z.covered≤n ∧ z.given=s.given+cash es := by
  induction es generalizing s with
  | nil => exact ⟨rfl,g,h,rfl⟩
  | cons e es ih =>
    have t := withinLimit f p n s e g h
    have q := ih _ t.2.1 t.2.2.1
    simp only [walk,List.foldl_cons,cash] at t q ⊢
    exact ⟨q.1.trans t.1,q.2.1,q.2.2.1,by rw [q.2.2.2,t.2.2.2,Nat.add_assoc]⟩



def admitted (f : File) (a : Act) (w : Window) (es : List (Item Delivery)) (n : Nat) :=
  refers f a && evidence f w es && Trace.ordered es && decide (0<n ∧ n≤f.damage.gross) &&
  decide (0<f.original.b.units) && f.damage.since.through f.original.terms.due

def run (f a p w es) := do
  let cap ← gross f w
  if admitted f a w es cap then some (cap,walk f p cap (start f) (seen w es)) else none

theorem account (f a p w es n z) : run f a p w es=some (n,z) ↔
    gross f w=some n ∧ admitted f a w es n=true ∧ walk f p n (start f) (seen w es)=z := by
  simp only [run,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,q,r,rfl,rfl⟩
    exact ⟨q,r,rfl⟩
  rintro ⟨q,r,rfl⟩
  exact ⟨n,q,r,rfl,rfl⟩

theorem conservation (f a p w es n z) (h : run f a p w es=some (n,z)) :
    z.retained+z.moved+z.toVictim+z.toProvider=f.original.b.units ∧
    z.covered+z.toVictim≤f.damage.gross ∧ z.covered≤n ∧
    z.toVictim+z.toProvider+z.covered+z.unused=cash (seen w es) := by
  obtain ⟨_,_,rfl⟩ := (account ..).mp h
  simpa only [State.account,State.recovery,State.given,start,Nat.add_zero,Nat.zero_add] using
    throughList f p n (start f) (seen w es) (Nat.zero_le _) (Nat.zero_le _)

theorem whole (f p s es) :
    walk f p f.damage.gross s es=es.foldl (step f p f.damage.gross) s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have m : limit f f.damage.gross s e=f.damage.gross := by
      simp only [limit,ceiling];split <;> omega
    simp only [walk,List.foldl_cons,applyOne,m] at ih ⊢
    exact ih _

theorem compatible (f a p w es z) (h : run f a p w es=some (f.damage.gross,z)) :
    review f p w es=some z := by
  obtain ⟨g,m,rfl⟩ := (account ..).mp h
  simp only [admitted,Bool.and_eq_true,and_assoc] at m
  exact (accounted ..).mpr ⟨g,m.2.1,(whole ..).symm⟩
end Dogma.Indemnify.Title.Partial
