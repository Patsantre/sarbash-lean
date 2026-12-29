import Dogma.CompetingCreditors


set_option autoImplicit false
namespace Dogma.Competition.Pools

def guaranteeFirst (r : Rights) (passes : Bool) (cap funds : Nat) : Both :=
  let a := first (secured r passes) cap
  let b := first (after r a) funds
  ⟨a,b,after (after r a) b⟩

def cashFirst (r : Rights) (passes : Bool) (cap funds : Nat) : Both :=
  let b := first r funds
  let a := first (secured (after r b) passes) cap
  ⟨a,b,after (after r b) a⟩

theorem canonical (r p c f b) :
    b ∈ combined .originalFirst r p c f ↔ b=guaranteeFirst r p c f := by
  simp only [combined,Joint.collect,List.mem_map,first_iff]
  constructor
  · rintro ⟨a,rfl,d,rfl,rfl⟩;rfl
  · rintro rfl;exact ⟨_,rfl,_,rfl,rfl⟩

theorem cashBound (r p c f) :
    let b := cashFirst r p c f
    b.security.old+b.money.old+b.shortfall.original=r.original ∧
    b.security.fresh+b.money.fresh+b.shortfall.successor=r.successor ∧
    b.security.old+b.security.fresh≤c ∧ b.money.old+b.money.fresh≤f := by
  cases p <;> simp [cashFirst,first,secured,after] <;> omega

theorem original (r p c f) :
    let a := guaranteeFirst r p c f
    let b := cashFirst r p c f
    a.security.old+a.money.old=min r.original (c+f) ∧
    b.security.old+b.money.old=min r.original (c+f) := by
  simp [guaranteeFirst,cashFirst,first,secured,after]
  omega

theorem identical (r c f) :
    let a := guaranteeFirst r true c f
    let b := cashFirst r true c f
    a.shortfall=b.shortfall ∧
    a.security.fresh+a.money.fresh=min r.successor (c+f-r.original) ∧
    b.security.fresh+b.money.fresh=min r.successor (c+f-r.original) := by
  simp [guaranteeFirst,cashFirst,first,secured,after]
  omega

theorem apart (r c f) :
    (cashFirst r false c f).security.fresh=0 ∧
    (guaranteeFirst r false c f).security.fresh=0 ∧
    (guaranteeFirst r false c f).shortfall.successor ≤
      (cashFirst r false c f).shortfall.successor := by
  simp [guaranteeFirst,cashFirst,first,secured,after]
  omega

theorem alternatives :
    guaranteeFirst ⟨60,40⟩ true 60 60=⟨⟨60,0⟩,⟨0,40⟩,⟨0,0⟩⟩ ∧
    cashFirst ⟨60,40⟩ true 60 60=⟨⟨0,40⟩,⟨60,0⟩,⟨0,0⟩⟩ ∧
    guaranteeFirst ⟨60,40⟩ false 60 60=⟨⟨60,0⟩,⟨0,40⟩,⟨0,0⟩⟩ ∧
    cashFirst ⟨60,40⟩ false 60 60=⟨⟨0,0⟩,⟨60,0⟩,⟨0,40⟩⟩ ∧
    cashFirst ⟨60,40⟩ true 39 60=⟨⟨0,39⟩,⟨60,0⟩,⟨0,1⟩⟩ := by decide
end Dogma.Competition.Pools
