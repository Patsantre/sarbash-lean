import Dogma.Reliance
set_option autoImplicit false
namespace Dogma.Personal.Plea
open Obligations.Surety (DebtorPosition Hearing Limitation)

inductive View where | personal | clause | combined
  deriving DecidableEq, Repr
structure Sale where
  price : Nat
  late : Bool
  shortfall : Nat
  reciprocal : Bool
  priceDue : Bool
  advance : Bool
  agreedChange : Bool
def withheld (x : Sale) :=
  if x.late && x.reciprocal && x.priceDue && !x.advance && !x.agreedChange then
    min x.price x.shortfall else 0
def borrowed (v : View) (x : Sale) (ban : Bool) (_stance : DebtorPosition) :=
  match v with
  | .personal => 0
  | .clause => if ban then 0 else withheld x
  | .combined => withheld x

theorem survive (s : DebtorPosition) (x : Sale) (ban : Bool) (n : Nat) (h : 0<n) :
    n ≤ borrowed .combined x ban s ↔
    x.late=true ∧ x.reciprocal=true ∧ x.priceDue=true ∧ x.advance=false ∧
    x.agreedChange=false ∧ n≤x.price ∧ n≤x.shortfall := by
  simp [borrowed,withheld,Nat.le_min]
  split
  · simp_all; try omega
  · rename_i no
    constructor
    · intro z;omega
    · rintro ⟨j,k,l,a,b,_⟩
      exact False.elim (no ⟨⟨⟨⟨j,k⟩,l⟩,a⟩,b⟩)
theorem incompatible (x : Sale) (s : DebtorPosition) (ban : Bool) :
    borrowed .clause x ban s≠borrowed .combined x ban s ↔
      ban=true ∧ 0<withheld x := by
  cases ban <;> simp [borrowed] <;> omega

structure Defence where
  valid : Bool
  termAlive : Bool
  conditions : Bool
  limitation : Limitation
  underlying : Limitation
  cap : Nat

def allow (d : Defence) (face held : Nat) :=
  if d.valid && d.termAlive && d.conditions &&
      decide (d.limitation≠.expiryPleadedBySurety ∧ d.underlying≠.expiryPleadedBySurety)
  then min d.cap (face-held) else 0
theorem allowed (d : Defence) (face held n : Nat) (pos : 0<n) :
    n ≤ allow d face held ↔ d.valid=true ∧ d.termAlive=true ∧ d.conditions=true ∧
      d.limitation≠.expiryPleadedBySurety ∧ d.underlying≠.expiryPleadedBySurety ∧
      n≤d.cap ∧ held+n≤face := by
  simp [allow];split
  · simp_all; try omega
  · rename_i no
    constructor
    · intro z;omega
    · rintro ⟨j,k,l,a,b,_⟩
      exact False.elim (no ⟨⟨⟨j,k⟩,l⟩,a,b⟩)

def record (stance : DebtorPosition) (ban : Bool) (h : Nat) (p q : Limitation) : Hearing Nat Nat :=
  {secured:=7,underlyingLimitation:=q,personalLimitation:=p,suspendedPrice:=h,
   contractualBan:=ban,debtorPosition:=stance}

theorem removal (s s' : DebtorPosition) (c c' : Bool) (n : Nat) (p q : Limitation) :
    (record s c n p q).banIsVoid=c ∧
    (record s c n p q).toPleas=(record s' c' n p q).toPleas ∧
    ((record s c n p q).barsSuit=true ↔
      q=.expiryPleadedBySurety ∨ p=.expiryPleadedBySurety) := by
  simp [record,Hearing.banIsVoid,Obligations.Surety.Pleas.barsSuit]

theorem old (i : Instrument) (ds : List Exposure) (h : Nat) (s s' : DebtorPosition)
    (d : Nat) (c c' : Bool) (p q : Limitation) :
    i.amount d ds [] none (some (record s c h p q))=
      i.amount d ds [] none (some (record s' c' h p q)) := rfl

def factory : Sale := ⟨70,true,70,true,true,false,false⟩
def live : Defence := ⟨true,true,true,.expiredWithoutPlea,.notExpired,40⟩
theorem tests :
    borrowed .personal factory false .silent=0 ∧
    borrowed .clause factory true .admittedDebt=0 ∧
    borrowed .combined factory true .admittedDebt=70 ∧
    borrowed .combined factory false .silent=70 ∧
    borrowed .combined factory true .waivedObjections=70 ∧
    borrowed .combined {factory with advance:=true} true .admittedDebt=0 ∧
    borrowed .combined {factory with agreedChange:=true} true .silent=0 ∧
    allow live 70 0=40 ∧ allow {live with termAlive:=false} 70 0=0 ∧
    allow {live with underlying:=.expiryPleadedBySurety} 70 0=0 ∧
    allow {live with valid:=false} 70 0=0 ∧ allow live 70 70=0 := by decide
end Dogma.Personal.Plea
