import Dogma.EarnestRelease
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Earnest.Hearing



inductive Use where | usual | special
  deriving Repr, DecidableEq

structure Voice where
  contract : Key
  party : Person
  whenKnown : Moment
  freely : Bool

structure File where
  sale : Sale
  payment : Payment
  material : Evidence
  invokes : Person
  voices : List Voice

def named (p : Person) (s : Sale) := p==s.buyer || p==s.seller
def states (f : File) (d : Moment) (p : Person) (b : Bool) :=
  f.voices.any fun x => x.contract==f.sale.id && x.party==p && x.whenKnown.through d && x.freely==b

theorem credited (f d p b) : states f d p b=true ↔
    ∃ x ∈ f.voices, x.contract=f.sale.id ∧ x.party=p ∧ x.whenKnown.through d=true ∧ x.freely=b := by
  simp [states,List.any_eq_true,and_assoc]

def free (f : File) (d : Moment) :=
  states f d f.sale.buyer true && states f d f.sale.seller true
def pressure (f : File) (d : Moment) :=
  states f d f.sale.buyer false || states f d f.sale.seller false

def original (f : File) (d : Moment) :=
  readAs f.sale d {f.material with conclusion:=none}

def reading (v : Use) (f : File) (d : Moment) :=
  let x := f.material.conclusion
  if v=.special ∧ x.any (fun a => available f.sale d a && a.how==Proof.witnesses &&
      a.supports != Intent.unknown)=true then
    (x.map Exhibit.supports).getD .unknown
  else readAs f.sale d f.material

def contrary (v : Use) (f : File) (d : Moment) :=
  opposed (original f d) (reading v f d)

def openCase (v : Use) (f : File) (t d : Moment) :=
  t.through d && named f.invokes f.sale && f.sale.buyer != f.sale.seller &&
    !pressure f d && !contrary v f d

def find (v : Use) (f : File) (t d : Moment) : Option Finding :=
  if openCase v f t d then
    let n := amount f.sale f.payment t
    if n=0 then some .notPaid
    else if n>f.sale.price then some .outsidePrice
    else if free f d && reading v f d==Intent.earnest then some .earnest
    else some .advance
  else none

theorem burden (v f t d) : openCase v f t d=true ↔
    t.through d=true ∧ (f.invokes=f.sale.buyer ∨ f.invokes=f.sale.seller) ∧
    f.sale.buyer≠f.sale.seller ∧ pressure f d=false ∧ contrary v f d=false := by
  simp [openCase,named,and_assoc]

theorem proved (v f t d) : find v f t d=some .earnest ↔
    openCase v f t d=true ∧ 0<amount f.sale f.payment t ∧ amount f.sale f.payment t≤f.sale.price ∧
    states f d f.sale.buyer true=true ∧ states f d f.sale.seller true=true ∧ reading v f d=.earnest := by
  by_cases p : 0<amount f.sale f.payment t
  · by_cases k : amount f.sale f.payment t≤f.sale.price
    · cases h : openCase v f t d <;> simp [find,free,p,k,h,Nat.ne_of_gt p,Nat.not_lt_of_ge k,and_assoc]
    · simp [find,p,k,Nat.ne_of_gt p,Nat.lt_of_not_ge k]
  · simp [find,p,Nat.eq_zero_of_not_pos p]

theorem presumed (v f t d) : find v f t d=some .advance ↔
    openCase v f t d=true ∧ 0<amount f.sale f.payment t ∧ amount f.sale f.payment t≤f.sale.price ∧
    (free f d=false ∨ reading v f d≠.earnest) := by
  by_cases p : 0<amount f.sale f.payment t
  · by_cases k : amount f.sale f.payment t≤f.sale.price
    · cases h : openCase v f t d <;> cases g : free f d <;> simp [find,h,g,p,k,Nat.ne_of_gt p,Nat.not_lt_of_ge k]
    · simp [find,p,k,Nat.ne_of_gt p,Nat.lt_of_not_ge k]
  · simp [find,p,Nat.eq_zero_of_not_pos p]



theorem eitherSide (v) (f : File) (t d p q) (a : named p f.sale=true) (b : named q f.sale=true) :
    find v {f with invokes:=p} t d=find v {f with invokes:=q} t d := by
  simp only [find,openCase,a,b,free,pressure,states,contrary,reading,original]

def cost (v : Use) (f : File) (t d : Moment) (o : Outcome) (loss : Nat) :=
  let n := amount f.sale f.payment t
  (find v f t d).bind fun k =>
    match response .combined k o none with
    | .responsible w => some (w,splitCash w n n,loss-n)
    | _ => none

theorem twoTexts (f : File) (t d : Moment) (v : Use)
    (a b : Exhibit) (h : available f.sale d a=true) (g : available f.sale d b=true)
    (i : a.how=.agreedText) (j : b.how=.agreedText) :
    find v {f with material:=⟨some a,some b⟩} t d =
    find v {f with material:=⟨some b,some a⟩} t d := by
  cases p : a.supports <;> cases q : b.supports <;>
    simp [find,openCase,contrary,opposed,original,reading,readAs,written,Option.any,Option.filter,
      free,pressure,states,h,g,i,j,p,q]

theorem exact (v f t d o loss p z l) :
    cost v f t d o loss=some (p,z,l) ↔
    find v f t d=some .earnest ∧ o=.broken (some p) ∧
    z=splitCash p (amount f.sale f.payment t) (amount f.sale f.payment t) ∧
    l=loss-amount f.sale f.payment t := by
  have c (k) := liable_iff .combined k o none p
  cases h : find v f t d with
  | none => simp [cost,h]
  | some k =>
    have z0 := c k
    cases e : response .combined k o none <;>
      simp [cost,h,e,eq_comm (a:=z),eq_comm (a:=l)] at z0 ⊢ <;> simp_all [and_assoc]
    intro y j _;rw [z0.mpr ⟨y,j⟩]

theorem ordinary (f : File) (t d p z l loss) (w : free f d=true) (g : openCase .usual f t d=true) :
    cost .usual f t d (.broken (some p)) loss=some (p,z,l) ↔
      defaultParts .refundOnly f.sale f.payment t d f.material p none loss=some (z,l) := by
  have h := ((burden ..).mp g).1
  have no : conflict f.sale d f.material=false := by
    have z := ((burden ..).mp g).2.2.2.2
    simpa [contrary,original,reading,conflict] using z
  simp [exact,proved,default_iff,reading,g,h,no,eq_comm (a:=z),eq_comm (a:=l)]
  simp [free] at w
  simp [w,and_assoc]
end Dogma.Earnest.Hearing
