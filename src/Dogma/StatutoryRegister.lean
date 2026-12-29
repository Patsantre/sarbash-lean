import Dogma.PromiseKinds



set_option autoImplicit false
namespace Dogma.Personal.Promise.Register

def lookup (c : Cover) (k : Key) :=
  c.catalogue.filter (fun b => b.key == k)

def viaList (c : Cover) (ks : List Key) (x : DebtBalance) (t : Moment) :=
  if c.guaranty.formation = .byLaw true ∧ x.file.debt.key ∈ ks ∧
    lookup c x.file.debt.key = [x.file.debt] then
    handle c (some (.keys ks)) x t else none

theorem identified (c ks x t r) :
    viaList c ks x t=some r ↔
    c.guaranty.formation=.byLaw true ∧ x.file.debt.key ∈ ks ∧
    lookup c x.file.debt.key=[x.file.debt] ∧
    Within {c with words:=.keys ks} x t ∧
    0<amount (prepare {c with words:=.keys ks} x t) x.due ∧
    r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,x.file.debt.key,
      .money x.currency,amount (prepare {c with words:=.keys ks} x t) x.due⟩ := by
  unfold viaList
  split
  · next yes =>
    rw [statutoryRule c _ x t yes.1,recover_iff]
    simp [yes.1,yes.2.1,yes.2.2]
  next no =>
    simp
    exact fun a b d => False.elim (no ⟨a,b,d⟩)

theorem unique {c ks ls x y t s r u}
    (a : viaList c ks x t=some r) (b : viaList c ls y s=some u)
    (k : x.file.debt.key=y.file.debt.key) : x.file.debt=y.file.debt := by
  have p := ((identified ..).mp a).2.2.1
  have q := ((identified ..).mp b).2.2.1
  rw [k,q] at p
  exact (List.cons.inj p).1.symm

open Window
def tryEntry (z : Bond) (c:=lawCover) (ks:=[7,8]) :=
  (viaList c ks (owed {fresh with debt:=z}) ⟨3,3⟩).map Suit.qty

theorem limits :
    tryEntry fresh.debt = some 80 ∧
    tryEntry {fresh.debt with units:=110}=none ∧
    tryEntry {fresh.debt with deal:=12}=none ∧
    tryEntry {fresh.debt with basis:=.injury}=none ∧
    tryEntry fresh.debt {lawCover with catalogue:=[old.debt]}=none ∧
    tryEntry fresh.debt {lawCover with catalogue:=[fresh.debt,loan 8 110]}=none ∧
    tryEntry fresh.debt {lawCover with catalogue:=[loan 8 110,fresh.debt]}=none ∧
    tryEntry fresh.debt lawCover [7]=none ∧
    (viaList lawCover [7,8] (owed old) ⟨3,3⟩).map Suit.qty=some 70 := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Promise.Register
