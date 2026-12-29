import Dogma.AssumedScope
set_option autoImplicit false
namespace Dogma.Assumption.Protection



inductive Warranty where | accessory | independent
  deriving Repr, DecidableEq
inductive Reading where | general | autonomy
  deriving Repr, DecidableEq
structure Endings where
  fullyPaid : Bool
  expired : Bool
  waived : Bool
  endedByDeal : Bool
  deriving Repr, DecidableEq
def ended (e : Endings) := e.fullyPaid || e.expired || e.waived || e.endedByDeal

def third (view : Reading) (w : Warranty) (released consent : Bool) (e : Endings) :=
  match w with
  | .accessory => !released || consent
  | .independent => !ended e && (view == Reading.autonomy || !released || consent)

theorem accessory (v : Reading) (b a : Bool) (e : Endings) :
    third v .accessory b a e=false ↔ b=true ∧ a=false := by
  cases b <;> cases a <;> simp [third]

def NoEnd (e : Endings) : Prop :=
  e.fullyPaid=false ∧ e.expired=false ∧ e.waived=false ∧ e.endedByDeal=false

theorem autonomous (b a : Bool) (e : Endings) :
    third .autonomy .independent b a e=true ↔ NoEnd e := by
  simp [third,NoEnd,ended,and_assoc]

theorem contrast (b a : Bool) (e : Endings) :
    third .general .independent b a e ≠ third .autonomy .independent b a e ↔
    b=true ∧ a=false ∧ NoEnd e := by
  have h : ended e=false ↔ NoEnd e := by simp [ended,NoEnd,and_assoc]
  rw [← h]
  cases b <;> cases a <;> cases eq : ended e <;> simp [third,eq]



open Obligations.DebtAssumption
inductive When where | atRelease | byHearing
  deriving Repr, DecidableEq

def reaches (v : When) (ref : Ref Key Person) (asset : Key)
    (release cut : Defence.Time) (m : AssetMove Key Person) :=
  m.ref == ref && m.property == asset && m.fromParty == ref.original &&
    m.toParty == ref.incoming && !(if v=.atRelease then release else cut).before m.passed

def moved (v : When) (ref : Ref Key Person) (asset : Key)
    (release cut seen : Defence.Time) (ms : List (AssetMove Key Person)) : Option Bool :=
  let rows := ms.filter (reaches v ref asset release cut)
  if rows.any (fun e => !seen.before e.known) then some true
  else if rows.isEmpty then some false else none

theorem moved_iff (v : When) (ref : Ref Key Person) (asset : Key)
    (release cut seen : Defence.Time) (ms : List (AssetMove Key Person)) :
    moved v ref asset release cut seen ms = some true ↔ ∃ m ∈ ms,
      m.ref=ref ∧ m.property=asset ∧ m.fromParty=ref.original ∧ m.toParty=ref.incoming ∧
      (if v=.atRelease then release else cut).before m.passed=false ∧ seen.before m.known=false := by
  have h : moved v ref asset release cut seen ms = some true ↔
      (ms.filter (reaches v ref asset release cut)).any (fun e => !seen.before e.known)=true := by
    unfold moved; dsimp only; repeat' split <;> simp_all
  rw [h]
  simp [reaches,List.any_eq_true,List.mem_filter,Bool.and_eq_true,and_assoc]

def own (release : Bool) (passed : Option Bool) :=
  if release then passed else some true
theorem own_iff (release : Bool) (passed : Option Bool) :
    (own release passed=some false ↔ release=true ∧ passed=some false) ∧
    (own release passed=some true ↔ release=false ∨ passed=some true) ∧
    (own release passed=none ↔ release=true ∧ passed=none) := by
  cases release <;> simp [own]




inductive PledgeView where | quotation | additionalPact deriving Repr, DecidableEq
inductive Reason where | property | agreement | ceased | unknown | outside
  deriving Repr, DecidableEq

def naming (c : SecurityFile Key Person) (release : Defence.Time)
    (p : Permission Key Person) :=
  p.security == c.id && p.transfer == c.ref && p.provider == c.ref.original &&
    p.creditor == c.ref.creditor && p.debtors.any (fun ds => decide (c.ref.incoming ∈ ds)) &&
    !release.before p.effective && p.agreedWithCreditor

theorem naming_iff (c release p) : naming c release p=true ↔
    p.security=c.id ∧ p.transfer=c.ref ∧ p.provider=c.ref.original ∧
    p.creditor=c.ref.creditor ∧ (∃ ds, p.debtors=some ds ∧ c.ref.incoming ∈ ds) ∧
    release.before p.effective=false ∧ p.agreedWithCreditor=true := by
  cases h : p.debtors <;> simp [naming,Option.any,h,and_assoc]

def fits (w : When) (c : SecurityFile Key Person) (asset : Key)
    (release cut seen : Defence.Time) :=
  c.provider == c.ref.original && c.ref.original != c.ref.creditor &&
    c.ref.original != c.ref.incoming && c.ref.incoming != c.ref.creditor &&
    c.asset == some asset && c.instrument.securedId == c.ref.debt &&
    c.instrument.method == .pledge && c.instrument.effective &&
    !release.before c.validFrom && !cut.before release && !seen.before cut &&
    !(c.ended.any (fun d => !cut.before d)) &&
    (c.moves.filter (reaches w c.ref asset release cut)).all (fun x => !x.known.before x.passed && !x.passed.before c.validFrom) &&
    (c.permissions.filter (naming c release)).all (fun x => !x.known.before x.effective)

def pact (c : SecurityFile Key Person) (release seen : Defence.Time) :=
  let xs := c.permissions.filter (naming c release)
  if xs.any (fun p => !seen.before p.known) then Reason.agreement
  else if xs.isEmpty then .ceased else .unknown

theorem pact_iff (c release seen) : pact c release seen=.agreement ↔
    ∃ p ∈ c.permissions, naming c release p=true ∧ seen.before p.known=false := by
  unfold pact
  dsimp only
  rw [← show (c.permissions.filter (naming c release)).any (fun p => !seen.before p.known)=true ↔
       ∃ p ∈ c.permissions, naming c release p=true ∧ seen.before p.known=false by
        simp [List.any_eq_true,List.mem_filter,and_assoc]]
  split
  · next yes => exact iff_of_true rfl yes
  · next no => exact iff_of_false (by split <;> decide) no

def released (v : PledgeView) (w : When) (c : SecurityFile Key Person) (asset : Key)
    (release cut seen : Defence.Time) :=
  if !fits w c asset release cut seen then Reason.outside else
  match moved w c.ref asset release cut seen c.moves with
  | some true => .property
  | none => .unknown
  | some false => if v=.quotation then .ceased else pact c release seen

theorem releasedByTransfer (v w c asset release cut seen) :
    released v w c asset release cut seen=.property ↔
      fits w c asset release cut seen=true ∧
      own true (moved w c.ref asset release cut seen c.moves)=some true := by
  have no : pact c release seen ≠ .property := by
    unfold pact; dsimp only; split <;> try decide
    split <;> decide
  unfold released own
  cases fits w c asset release cut seen <;>
    cases g : moved w c.ref asset release cut seen c.moves <;> simp
  rename_i y
  cases v <;> cases y <;> simp [no]

theorem preserved (v w c asset release cut seen) :
    released v w c asset release cut seen=.property ↔
    fits w c asset release cut seen=true ∧ ∃ m ∈ c.moves,
      m.ref=c.ref ∧ m.property=asset ∧ m.fromParty=c.ref.original ∧ m.toParty=c.ref.incoming ∧
      m.passed.before c.validFrom=false ∧
      (if w=.atRelease then release else cut).before m.passed=false ∧
      m.known.before m.passed=false ∧ seen.before m.known=false := by
  rw [releasedByTransfer]
  simp only [own,if_true,moved_iff]
  apply and_congr_right;intro ok
  constructor
  · rintro ⟨m,i,r,p,f,t,d,s⟩
    have mem : m ∈ c.moves.filter (reaches w c.ref asset release cut) :=
      List.mem_filter.mpr ⟨i,by simp [reaches,r,p,f,t,d]⟩
    unfold fits at ok
    have stamps := (List.all_eq_true.mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).2) m mem
    simp [Bool.and_eq_true] at stamps
    exact ⟨m,i,r,p,f,t,stamps.2,d,stamps.1,s⟩
  · rintro ⟨m,i,r,p,f,t,_,d,_,s⟩
    exact ⟨m,i,r,p,f,t,d,s⟩

theorem releasedByPact (v w c asset release cut seen) :
    released v w c asset release cut seen=.agreement ↔
      fits w c asset release cut seen=true ∧
      moved w c.ref asset release cut seen c.moves=some false ∧ v=.additionalPact ∧
      ∃ p ∈ c.permissions, naming c release p=true ∧ seen.before p.known=false := by
  rw [←pact_iff]
  cases h : fits w c asset release cut seen <;>
    cases g : moved w c.ref asset release cut seen c.moves <;> simp [released,h,g]
  rename_i y
  cases v <;> cases y <;> simp

theorem quotation (w c asset release cut seen) (h : fits w c asset release cut seen=true) :
    released .quotation w c asset release cut seen=.ceased ↔
      moved w c.ref asset release cut seen c.moves=some false := by
  cases g : moved w c.ref asset release cut seen c.moves <;> simp [released,h,g]
  rename_i y
  cases y <;> decide

theorem proceeds (price ahead limit k : Nat) :
    (Obligations.Surety.Collateral.mk price ahead).recoverable limit=k ↔
      k ≤ limit ∧ k ≤ price-ahead ∧ (k=limit ∨ k=price-ahead) := by
  unfold Obligations.Surety.Collateral.recoverable
  dsimp only; omega

end Dogma.Assumption.Protection
