import Dogma.UnityMove
set_option autoImplicit false
namespace Dogma.Unity.Paper




structure Position where
  bond : Bond
  guarantor : Person
  survives : Bool
  deriving DecidableEq, Repr

def supports (p : Position) := {p.bond with basis:=.guarantee,debtor:=p.guarantor}

structure Order where
  key : Key
  seller : Person
  buyer : Person
  takesEffect : Bool
  deriving DecidableEq, Repr

def valid (p : Position) (z : Item Order) :=
  z.deal == p.bond.deal && z.what.key == p.bond.key && z.what.seller == p.bond.creditor &&
  z.what.buyer != z.what.seller && z.what.buyer != p.bond.debtor && z.what.takesEffect

def Valid (p : Position) (z : Item Order) :=
  z.deal=p.bond.deal ∧ z.what.key=p.bond.key ∧ z.what.seller=p.bond.creditor ∧
  z.what.buyer≠z.what.seller ∧ z.what.buyer≠p.bond.debtor ∧ z.what.takesEffect=true

def move (special : Bool) (p : Position) (z : Item Order) : Position :=
  let q := {p with bond:={p.bond with creditor:=z.what.buyer}}
  {q with survives:= p.survives && rule (supports q) false special != .gone}

theorem keeps (s p z) :
    (move s p z).survives=true ↔ p.survives=true ∧ (p.guarantor≠z.what.buyer ∨ s=true) := by
  simp [move,rule,supports]
  by_cases h : p.guarantor=z.what.buyer <;> cases s <;> simp [h]

def chain (s : Bool) (p : Position) : List (Item Order) → Option Position
  | [] => some p
  | z::zs => if valid p z then chain s (move s p z) zs else none

inductive Path (s : Bool) : Position → List (Item Order) → Position → Prop
  | done (p) : Path s p [] p
  | step {p z zs q} : Valid p z → Path s (move s p z) zs q → Path s p (z::zs) q

theorem chain_iff (s p zs q) : chain s p zs=some q ↔ Path s p zs q := by
  induction zs generalizing p with
  | nil =>
    constructor
    · simp [chain];rintro rfl;exact .done _
    · intro h;cases h;rfl
  | cons z zs ih =>
    have v : valid p z=true ↔ Valid p z := by simp [valid,Valid,and_assoc]
    constructor
    · rw [chain]; split
      · next h => intro u;exact .step (v.mp h) ((ih _).mp u)
      · intro h;cases h
    · intro h;cases h with
      | step y t => rw [chain,if_pos (v.mpr y)];exact (ih _).mpr t

def readAt (s : Bool) (p : Position) (t : Moment) (zs : List (Item Order)) :=
  if Trace.ordered zs then chain s p (zs.filter (fun z => z.time.through t)) else none

theorem public (s p t zs q) :
    readAt s p t zs=some q ↔ Trace.Admissible zs ∧
      Path s p (zs.filter (fun z => z.time.through t)) q := by
  rw [←Trace.ordered_iff,←chain_iff]
  unfold readAt;split <;> simp_all

theorem continuous {s p zs q} (u : Path s p zs q) :
    q.bond.debtor=p.bond.debtor ∧ q.bond.units=p.bond.units ∧
    q.bond.key=p.bond.key ∧ q.guarantor=p.guarantor ∧
    (q.survives=true ↔ p.survives=true ∧ (s=true ∨ ∀ z ∈ zs, z.what.buyer≠p.guarantor)) := by
  induction u with
  | done p => simp
  | @step p z zs q _ _ ih =>
    refine ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,?_⟩
    rw [ih.2.2.2.2,keeps]
    change _ ∧ (s=true ∨ ∀ x ∈ zs, x.what.buyer≠p.guarantor) ↔ _
    cases s <;> simp [ne_comm,and_assoc]

def distinctDemand (p : Position) := p.survives && p.guarantor != p.bond.creditor

theorem back (s p z y) (g : z.what.buyer = p.guarantor) (k : y.what.buyer≠p.guarantor) :
    distinctDemand (move s p z)=false ∧
      (distinctDemand (move s (move s p z) y)=true ↔ p.survives=true ∧ s=true) := by
  have a : p.guarantor≠y.what.buyer := Ne.symm k
  simp only [distinctDemand,Bool.and_eq_true,bne_iff_ne,keeps]
  simp [move,g,a]

def start : Position := ⟨Trials.student.b,6,true⟩
def buys : Item Order := ⟨11,17,⟨8,1⟩,⟨7,3,6,true⟩⟩
def sells : Item Order := ⟨12,17,⟨8,2⟩,⟨7,6,9,true⟩⟩
def watch (s : Bool) (k : Nat) :=
  (readAt s start ⟨8,k⟩ [buys,sells]).map fun p =>
    (p.bond.debtor,p.bond.creditor,p.bond.units,p.survives,distinctDemand p)

theorem example3686 :
    watch true 0=some (2,3,75,true,true) ∧ watch true 1=some (2,6,75,true,false) ∧
    watch true 2=some (2,9,75,true,true) ∧ watch false 1=some (2,6,75,false,false) ∧
    watch false 2=some (2,9,75,false,false) ∧
    readAt true start ⟨8,2⟩ [sells,buys]=none ∧
    readAt true start ⟨8,2⟩ [buys,{sells with what:={sells.what with seller:=3}}]=none ∧
    readAt true start ⟨8,2⟩ [buys,{sells with uid:=11}]=none := by
  repeat' first | apply And.intro | rfl

def held := supports (move true start buys)
theorem evidence :
    outcome held .no .no=.yes ∧ outcome held .no .yes=.no ∧
    outcome held .no .unknown=.unknown ∧ outcome held .conflict .yes=.conflict ∧
    outcome held .yes .unknown=.no ∧ outcome start.bond .no .unknown=.no := by
  repeat' first | apply And.intro | rfl

theorem distinctAt (s p t zs q) (ok : readAt s p t zs=some q) :
    distinctDemand q=true ↔
    p.survives=true ∧ p.guarantor≠q.bond.creditor ∧
      (s=true ∨ ∀ z ∈ zs, z.time.through t=true → z.what.buyer≠p.guarantor) := by
  have e := continuous (((public ..).mp ok).2)
  simp only [distinctDemand,Bool.and_eq_true,bne_iff_ne,e.2.2.2.2,e.2.2.2.1,List.mem_filter]
  constructor
  · rintro ⟨⟨a,b|b⟩,c⟩
    · exact ⟨a,c,.inl b⟩
    · exact ⟨a,c,.inr (fun z h u => b z ⟨h,u⟩)⟩
  · rintro ⟨a,c,b|b⟩
    · exact ⟨⟨a,.inl b⟩,c⟩
    · exact ⟨⟨a,.inr (fun z h => b z h.1 h.2)⟩,c⟩
end Dogma.Unity.Paper
