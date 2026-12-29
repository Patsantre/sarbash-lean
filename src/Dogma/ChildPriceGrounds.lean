import Dogma.FarmAppearance
import Dogma.CitizenWaitRight




set_option autoImplicit false
namespace Dogma.Plural.Farm.ChildPrice

inductive Kin where | fatherSon | different | unclear
  deriving Repr, DecidableEq

inductive Seller where | father | son
  deriving Repr, DecidableEq

def Seller.other : Seller → Seller
  | .father => .son
  | .son => .father

structure Sale where
  farmer : Person
  parent : Person
  child : Person
  price : Nat
  kin : Kin
  parentAdult : Option Moment
  childAdult : Option Moment
  deriving Repr, DecidableEq

def Sale.name (s : Sale) : Seller → Person
  | .father => s.parent
  | .son => s.child

def Sale.file (s : Sale) := money ⟨⟨s.farmer,[]⟩,⟨s.parent,[s.child]⟩,.another⟩ s.price
def Sale.route (s : Sale) (p : Seller) := s.file.route s.farmer (s.name p)

def matchesExample (s : Sale) (t : Moment) :=
  s.kin == .fatherSon && s.parentAdult.any (·.through t) &&
  s.childAdult.any (·.through t) && wellFormed s.file

def Adults (s : Sale) (t : Moment) :=
  s.kin = .fatherSon ∧ (∃ u, s.parentAdult = some u ∧ u.through t = true) ∧
  (∃ u, s.childAdult = some u ∧ u.through t = true) ∧ Frame s.file

theorem example_iff (s t) : matchesExample s t = true ↔ Adults s t := by
  cases a : s.parentAdult <;> cases b : s.childAdult <;>
    simp [matchesExample,Adults,a,b,Option.any,frame_iff,and_assoc]



theorem independent {s t} (h : Adults s t) (p : Seller) :
    s.name p ≠ s.name p.other ∧
    internal s.file .holders (s.name p) (s.name p.other) = true ∧
    external s.file s.farmer (s.name p) = true ∧
    (s.route p).answer ≠ (s.route p.other).answer := by
  have d : Many.Distinct [s.parent,s.child] := h.2.2.2.2.1
  have neq : s.parent ≠ s.child := by
    cases d with
    | cons m _ => exact fun k => m (List.mem_cons.mpr (.inl k))
  cases p <;> simp [inside,endpoints,Sale.file,Sale.route,Sale.name,Seller.other,
    money,File.side,Parties.Side.ids,File.route,Bond.answer,neq,Ne.symm neq]

inductive Act where | message | accept
  deriving Repr, DecidableEq

structure Question where
  principalDebt : Bond
  delegate : Person
  act : Act
  deriving Repr, DecidableEq

def question (s : Sale) (p : Seller) (a : Act) : Question :=
  ⟨s.route p.other, s.name p, a⟩



structure Writing where
  grant : Verification.Company.Grant
  message : Bool
  personalSigned : Bool
  signature : Evidence
  issued : Moment
  deriving Repr, DecidableEq

def Writing.contains (w : Writing) : Act → Bool
  | .message => w.message
  | .accept => w.grant.forReceipt



def Writing.fits (w : Writing) (q : Question) (t : Moment) :=
  let g := w.grant
  !g.firm && !g.specialForm && w.personalSigned && g.signatory == g.creditor &&
  g.creditor == q.principalDebt.creditor && g.debt == q.principalDebt &&
  g.representative == q.delegate && w.contains q.act && g.signed.through w.issued &&
  w.issued.through t && g.expires.all t.earlier

def Written (w : Writing) (q : Question) (t : Moment) :=
  w.grant.firm = false ∧ w.grant.specialForm = false ∧ w.personalSigned = true ∧
  w.grant.signatory = w.grant.creditor ∧ w.grant.creditor = q.principalDebt.creditor ∧
  w.grant.debt = q.principalDebt ∧ w.grant.representative = q.delegate ∧
  (match q.act with | .message => w.message | .accept => w.grant.forReceipt) = true ∧
  w.grant.signed.through w.issued = true ∧ w.issued.through t = true ∧
  ∀ u, w.grant.expires = some u → t.earlier u = true

theorem writing_iff (w q t) : w.fits q t = true ↔ Written w q t := by
  simp [Writing.fits, Written, Writing.contains, Verification.CitizenWait.term_iff,
    Verification.CitizenWait.InTerm,and_assoc]



inductive Basis where | statute | contract | residual
  deriving Repr, DecidableEq

inductive Source where | writing | separate (b : Basis)
  deriving Repr, DecidableEq

inductive Entry where
  | document (w : Writing)
  | title (basis : Basis) (power : Act) (agent : Deposit.Agent)
  deriving Repr, DecidableEq

def Entry.source : Entry → Source
  | .document _ => .writing
  | .title b _ _ => .separate b

def Entry.proof : Entry → Evidence
  | .document w => w.signature
  | .title .. => .yes

def Entry.applies (q : Question) (t : Moment) : Entry → Bool
  | .document w => w.fits q t
  | .title _ a g => a == q.act && g.paper.who == q.delegate &&
      Deposit.current q.principalDebt t g

def Applies (q : Question) (t : Moment) : Entry → Prop
  | .document w => Written w q t
  | .title _ a g => a = q.act ∧ g.paper.who = q.delegate ∧ Deposit.Existing q.principalDebt t g

theorem applies_iff (q t e) : Entry.applies q t e = true ↔ Applies q t e := by
  cases e <;> simp [Entry.applies, Applies, writing_iff, Deposit.current_iff, and_assoc]

inductive Inquiry where | legal | any
  deriving Repr, DecidableEq

def Inquiry.sources : Inquiry → List Source
  | .legal => [.separate .statute]
  | .any => [.separate .statute, .separate .contract, .writing, .separate .residual]

theorem exhaustive (b : Source) : b ∈ Inquiry.any.sources := by
  cases b with
  | writing => decide
  | separate a => cases a <;> decide



structure Survey where
  scope : Question
  source : Source
  start : Moment
  last : Moment
  deriving Repr, DecidableEq

structure Inventory where
  rows : List Entry
  surveys : List Survey
  deriving Repr, DecidableEq

def closed (i : Inventory) (v : Inquiry) (q : Question) (t : Moment) :=
  v.sources.all fun b => i.surveys.any fun x =>
    x.scope == q && x.source == b && t.inside x.start x.last

def Complete (i : Inventory) (v : Inquiry) (q : Question) (t : Moment) :=
  ∀ b ∈ v.sources, ∃ x ∈ i.surveys, x.scope = q ∧ x.source = b ∧
    x.start.through t = true ∧ t.through x.last = true

theorem closed_iff (i v q t) : closed i v q t = true ↔ Complete i v q t := by
  simp [closed,Complete,List.all_eq_true,List.any_eq_true,Moment.inside,and_assoc]

def found (i : Inventory) (v : Inquiry) (q : Question) (t : Moment) (z : Evidence) :=
  i.rows.any fun e => decide (e.source ∈ v.sources) && e.applies q t && e.proof == z

def Witness (i : Inventory) (v : Inquiry) (q : Question) (t : Moment) (z : Evidence) :=
  ∃ e ∈ i.rows, e.source ∈ v.sources ∧ Applies q t e ∧ e.proof = z

theorem found_iff (i v q t z) : found i v q t z = true ↔ Witness i v q t z := by
  simp [found,Witness,List.any_eq_true,applies_iff,and_assoc]

def power (s : Sale) (p : Seller) (a : Act) (i : Inventory) (t : Moment)
    (v : Inquiry := .any) : Evidence :=
  let q := question s p a
  if !matchesExample s t then .unknown
  else if found i v q t .conflict then .conflict
  else if found i v q t .yes then .yes
  else if closed i v q t && !found i v q t .unknown then .no
  else .unknown

theorem positive_iff (s p a i t v) :
    power s p a i t v = .yes ↔ Adults s t ∧
      ¬ Witness i v (question s p a) t .conflict ∧ Witness i v (question s p a) t .yes := by
  simp only [power,← example_iff,← found_iff,Bool.not_eq_true]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

def NothingElse (i : Inventory) (v : Inquiry) (q : Question) (t : Moment) :=
  ∀ e ∈ i.rows, e.source ∈ v.sources → Applies q t e → e.proof = .no

theorem nothing_iff (i v q t) : NothingElse i v q t ↔
    ¬ Witness i v q t .conflict ∧ ¬ Witness i v q t .yes ∧ ¬ Witness i v q t .unknown := by
  constructor
  · intro h
    repeat' first | apply And.intro | (rintro ⟨e,m,k,u,z⟩; rw [h e m k u] at z; cases z)
  · rintro ⟨c,y,u⟩ e m k d
    cases h : e.proof with
    | yes => exact (y ⟨e,m,k,d,h⟩).elim
    | conflict => exact (c ⟨e,m,k,d,h⟩).elim
    | unknown => exact (u ⟨e,m,k,d,h⟩).elim
    | no => rfl

theorem negative_iff (s p a i t v) :
    power s p a i t v = .no ↔ Adults s t ∧
      Complete i v (question s p a) t ∧ NothingElse i v (question s p a) t := by
  simp only [power,nothing_iff,← example_iff,← found_iff,← closed_iff,Bool.not_eq_true,
    Bool.and_eq_true]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem gap (s p a i t v) (h : ¬ Complete i v (question s p a) t)
    (k : NothingElse i v (question s p a) t) : power s p a i t v = .unknown := by
  obtain ⟨c,y,_⟩ := (nothing_iff ..).mp k
  simp [power,Bool.and_eq_true,closed_iff,found_iff,h,c,y]

theorem law_iff (s p a i t) : power s p a i t .legal = .yes ↔ Adults s t ∧
    ∃ g, Entry.title .statute a g ∈ i.rows ∧ g.paper.who = s.name p ∧
      Deposit.Existing (s.route p.other) t g := by
  rw [positive_iff]
  apply and_congr_right
  intro _
  have clear : ¬ Witness i .legal (question s p a) t .conflict := by
    rintro ⟨e,_,j,_,k⟩
    cases e <;> simp [Inquiry.sources,Entry.source,Entry.proof] at *
  rw [and_iff_right clear]
  constructor
  · rintro ⟨e,m,b,h,_⟩
    cases e with
    | document => simp [Inquiry.sources,Entry.source] at b
    | title src act g =>
      simp [Inquiry.sources,Entry.source] at b
      subst src
      obtain ⟨rfl,w,d⟩ : act = a ∧ _ := h
      exact ⟨g,m,w,d⟩
  · rintro ⟨g,m,w,d⟩
    exact ⟨_,m,by simp [Entry.source,Inquiry.sources],⟨rfl,w,d⟩,rfl⟩

theorem outside {s t} (h : ¬ Adults s t) (p a i v) :
    power s p a i t v = .unknown := by
  rw [← example_iff,Bool.not_eq_true] at h
  simp [power,h]



theorem kinAlone (s t i) (adults : Adults s t)
    (inventory : ∀ p a, Complete i .any (question s p a) t)
    (alone : ∀ p a, NothingElse i .any (question s p a) t) (p a) :
    s.name p ≠ s.name p.other ∧ external s.file s.farmer (s.name p) = true ∧
    power s p a i t .legal = .no ∧ power s p a i t .any = .no := by
  have sep := independent adults p
  refine ⟨sep.1,sep.2.2.1,(negative_iff ..).mpr ⟨adults,?_,?_⟩,
    (negative_iff ..).mpr ⟨adults,inventory p a,alone p a⟩⟩
  · exact fun b _ => inventory p a b (exhaustive b)
  · exact fun e m _ => alone p a e m (exhaustive e.source)

end Dogma.Plural.Farm.ChildPrice
