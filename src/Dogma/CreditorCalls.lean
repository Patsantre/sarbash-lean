import Dogma.CreditorNamed
set_option autoImplicit false
open List
namespace Dogma.Rank.Order.Pool.Terms.Named.Calls




structure Pact where
  money : Text
  calls : List (Clause Bond)
  deriving Repr, DecidableEq
abbrev Marks := List (Person × Pact)

def project (p : Pact) (s : Marks) : Votes :=
  (s.filter fun z => z.2 == p).map fun z => (z.1,p.money)

theorem vote (p s a) : (a,p.money) ∈ project p s ↔ (a,p) ∈ s := by
  simp only [project,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,and_true]
  exact ⟨fun ⟨⟨a,b⟩,⟨u,h⟩,m⟩ => by dsimp at h m; subst a b; exact u,
    fun h => ⟨_,⟨h,rfl⟩,rfl⟩⟩

def uses (c : Clause Bond) : List Bond :=
  match c with
  | .atom b => [b]
  | .deny q => uses q
  | .both q r | .either q r => uses q ++ uses r

def authorizedCalls (p : Pact) (s : Marks) :=
  valid p.money (project p s) &&
  p.calls.all fun c => (uses c).all fun b => decide (b ∈ p.money.base.claims)

def Authorized (p : Pact) (s : Marks) :=
  Signed p.money (project p s) ∧
  ∀ c ∈ p.calls, ∀ b ∈ uses c, b ∈ p.money.base.claims

theorem authorized_iff (p s) : authorizedCalls p s = true ↔ Authorized p s := by
  simp [authorizedCalls,Authorized,valid_iff,List.all_eq_true]

theorem signatures {p s} (h : Authorized p s) :
    ∀ b ∈ p.money.base.claims, (b.creditor,p) ∈ s ∧ b.creditor ≠ p.money.base.debtor := by
  intro b m
  obtain ⟨a,j⟩ := voters h.1 b m
  exact ⟨(vote ..).mp a,j⟩



def subsets : Schedule → List Schedule
  | [] => [[]]
  | b::bs => let ys := subsets bs; ys ++ ys.map (List.cons b)

inductive Extract : Schedule → Schedule → Prop
  | nil : Extract [] []
  | skip {xs bs} (b : Bond) : Extract xs bs → Extract xs (b::bs)
  | take {xs bs} (b : Bond) : Extract xs bs → Extract (b::xs) (b::bs)

theorem Extract.subset {xs bs} (e : Extract xs bs) {y} (m : y ∈ xs) : y ∈ bs := by
  induction e with
  | nil => exact m
  | skip b _ ih => exact .tail b (ih m)
  | take b _ ih => exact List.mem_cons.mpr (Or.imp_right ih (List.mem_cons.mp m))

theorem subsets_iff (bs xs : Schedule) : xs ∈ subsets bs ↔ Extract xs bs := by
  induction bs generalizing xs with
  | nil =>
    simp only [subsets,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun e => e ▸ .nil, fun e => by cases e; rfl⟩
  | cons b bs ih =>
    rw [subsets,Joint.append,List.mem_map,ih]
    constructor
    · rintro (h|⟨ys,k,rfl⟩)
      · exact Extract.skip b h
      exact Extract.take b ((ih ys).mp k)
    intro e
    cases e with
    | skip _ u => exact .inl u
    | take _ u => exact .inr ⟨_,(ih _).mpr u,rfl⟩

structure Plan where
  payment : Behaviour
  claims : Schedule
  deriving Repr, DecidableEq

def requesting (bs : Schedule) (p : Person) := decide (p ∈ bs.map Bond.creditor)

def link (d : Draft) (x : Plan) :=
  Extract x.claims d.claims ∧
  ∀ p, p ∈ x.payment.callNow ↔ ∃ b ∈ x.claims, b.creditor = p

def linked (d : Draft) (x : Plan) :=
  selected (requesting x.claims) (parties d) == x.payment.callNow

theorem exactly (d : Draft) (x : Plan) (q : Space d x.payment) (m : Extract x.claims d.claims) :
    linked d x = true ↔ link d x := by
  obtain ⟨_,_,f,e⟩ := q
  simp only [linked,beq_iff_eq,link, m, true_and]
  constructor
  · intro h p
    rw [← h,selected_iff,requesting,decide_eq_true_eq,List.mem_map]
    exact ⟨And.right, fun ⟨b,u,j⟩ => ⟨List.mem_map.mpr ⟨b,m.subset u,j⟩,b,u,j⟩⟩
  intro h
  rw [← e]
  apply insensitive
  intro p u
  have j := h p
  rw [← e,selected_iff,and_iff_right u] at j
  simp only [requesting]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.mem_map,j]

end Dogma.Rank.Order.Pool.Terms.Named.Calls
