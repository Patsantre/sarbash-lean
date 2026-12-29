import Dogma.EarnestDocument



set_option autoImplicit false
namespace Dogma.Earnest.Right
open Paper (Folder file ruling)

structure Incident where
  id : Key
  contract : Key
  liable : Person
  failed : Bool
  established : Moment
  damages : Nat

def who (x : Folder) (p : Person) : Option Side :=
  if p=x.sale.buyer then some .giver else if p=x.sale.seller then some .taker else none

def Party (x : Folder) (p : Person) (s : Side) :=
  match s with
  | .giver => p=x.sale.buyer
  | .taker => p=x.sale.seller ∧ p≠x.sale.buyer

theorem side (x p s) : who x p=some s ↔ Party x p s := by
  cases s <;> simp [who,Party] <;> split <;> simp_all

def live (x : Folder) (b : Incident) (t : Moment) :=
  b.contract==x.sale.id && b.failed && x.sale.due.earlier b.established &&
  x.payment.transferred.through b.established && b.established.through t

def Serious (x : Folder) (b : Incident) (t : Moment) :=
  b.contract=x.sale.id ∧ b.failed=true ∧ x.sale.due.earlier b.established=true ∧
  x.payment.transferred.through b.established=true ∧ b.established.through t=true

theorem relevant (x b t) : live x b t=true ↔ Serious x b t := by
  simp [live,Serious,and_assoc]




structure Account where
  obligor : Person
  beneficiary : Person
  components : Parts
  extra : Nat
  cashFrom : Person
  cashTo : Person
  deriving DecidableEq, Repr

def other (x : Folder) : Side → Person
  | .giver => x.sale.seller
  | .taker => x.sale.buyer

def rights (x : Folder) (b : Incident) (t d : Moment) : Option Account := do
  if !live x b t then none else
  let s ← who x b.liable
  let (_,parts,loss) ← Hearing.cost .usual (file x d) t d (.broken (some s)) b.damages
  return ⟨b.liable,other x s,parts,loss,x.payment.recipient,x.payment.payer⟩

def Due (x : Folder) (b : Incident) (t d : Moment) (y : Account) :=
  Serious x b t ∧ ruling x t d=some .earnest ∧
    ∃ s, Party x b.liable s ∧
      let z := amount x.sale x.payment t
      y=⟨b.liable,other x s,splitCash s z z,b.damages-z,x.payment.recipient,x.payment.payer⟩

theorem bill (x b t d y) : rights x b t d=some y ↔ Due x b t d y := by
  have convertBill (s : Side) (a : Side × Parts × Nat) :
      Hearing.cost .usual (file x d) t d (.broken (some s)) b.damages=some a ↔
        ruling x t d=some .earnest ∧
        a=⟨s,splitCash s (amount x.sale x.payment t) (amount x.sale x.payment t),
          b.damages-amount x.sale x.payment t⟩ := by
    obtain ⟨p,z,l⟩ := a
    simp only [Hearing.exact,Prod.mk.injEq,Outcome.broken.injEq,Option.some.injEq,ruling]
    simp [file,eq_comm (a:=s)]
    rintro _ rfl _; rfl
  simp only [rights,Due,←relevant,←side]
  cases k : live x b t <;> simp [k]
  cases who x b.liable with
  | none => simp
  | some s =>
    cases h : Hearing.cost .usual (file x d) t d (.broken (some s)) b.damages with
    | none =>
      have a : ruling x t d≠some .earnest := by
        intro v
        have h' := (convertBill s _).mpr ⟨v,rfl⟩
        rw [h] at h';cases h'
      simp [h,a]
    | some u =>
      obtain ⟨g,rfl⟩ := (convertBill ..).mp h
      simp [h,g,eq_comm (b:=y)]

theorem parties (x b t d y) (h : rights x b t d=some y) :
    y.obligor=b.liable ∧ y.obligor≠y.beneficiary ∧
    let z := amount x.sale x.payment t
    ((y.obligor=x.payment.payer ∧ y.beneficiary=x.payment.recipient ∧ y.components=⟨0,z,0⟩) ∨
     (y.obligor=x.payment.recipient ∧ y.beneficiary=x.payment.payer ∧ y.components=⟨z,0,z⟩)) ∧
    y.extra=b.damages-z := by
  obtain ⟨_,h',s,p,rfl⟩ := (bill ..).mp h
  have a := ((Paper.earnest ..).mp h').2.1
  obtain ⟨_,i,j,_,_,diff,_⟩ := (paid x.sale x.payment t _ a).mp rfl
  cases s <;> simp [Party] at p
  · simp [other,p,i,j,diff,splitCash]
  · simp [other,p.1,i,j,Ne.symm diff,splitCash]

theorem net (x b t d y) (h : rights x b t d=some y) :
    let z := amount x.sale x.payment t
    y.components.retained+y.components.principal=z ∧
    y.components.retained+y.components.separate=z ∧
    y.components.retained+y.components.separate+y.extra=max z b.damages := by
  obtain ⟨_,_,s,_,rfl⟩ := (bill ..).mp h
  exact ⟨(two_accounts ..).1,(two_accounts ..).2,equal_cost ..⟩

theorem loss (x b t d y) (h : rights x b t d=some y) (n : Nat) (pos : 0<n) :
    n≤y.extra ↔ amount x.sale x.payment t+n≤b.damages := by
  rw [(parties x b t d y h).2.2.2]
  omega

theorem both (x b t d) (h : Serious x b t) (g : ruling x t d=some .earnest) :
    let z := amount x.sale x.payment t
    rights x {b with liable:=x.sale.buyer} t d=some ⟨x.sale.buyer,x.sale.seller,⟨0,z,0⟩,b.damages-z,x.payment.recipient,x.payment.payer⟩ ∧
    rights x {b with liable:=x.sale.seller} t d=some ⟨x.sale.seller,x.sale.buyer,⟨z,0,z⟩,b.damages-z,x.payment.recipient,x.payment.payer⟩ := by
  have a := ((Paper.earnest ..).mp g).2.1
  have diff := ((paid x.sale x.payment t _ a).mp rfl).2.2.2.2.2.1
  exact ⟨(bill ..).mpr ⟨h,g,.giver,rfl,by simp [other,splitCash]⟩,
    (bill ..).mpr ⟨h,g,.taker,⟨rfl,Ne.symm diff⟩,rfl⟩⟩
end Dogma.Earnest.Right
