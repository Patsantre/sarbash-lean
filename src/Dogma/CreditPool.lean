import Dogma.PactVersions



set_option autoImplicit false
namespace Dogma.Rank.Order.Pool
abbrev Rows := List (Bond × Nat)
structure Proposal where
  serial : Key
  debtor : Person
  unit : Key
  total : Nat
  rows : Rows
  queue : Bool
  deriving Repr, DecidableEq
def claims (p : Proposal) := p.rows.map Prod.fst
def divide (queue : Bool) : Nat → Rows → Bool
  | n, [] => n == 0
  | n, (b,a)::xs =>
    decide (a ≤ n ∧ a ≤ b.units ∧ (queue=true → a=min b.units n)) && divide queue (n-a) xs

def SplitOf (q : Bool) : Nat → Rows → Prop
  | n, [] => n = 0
  | n, (b,a)::xs => a ≤ n ∧ a ≤ b.units ∧ (q=true → a=min b.units n) ∧ SplitOf q (n-a) xs

theorem exact (q n xs) : divide q n xs=true ↔ SplitOf q n xs := by
  induction xs generalizing n with
  | nil => simp [divide,SplitOf]
  | cons a xs ih => cases a; simp only [divide,SplitOf,Bool.and_eq_true,decide_eq_true_eq,ih,and_assoc]

def total : Rows → Nat
  | [] => 0
  | x::xs => x.2 + total xs

theorem conserved (q n xs) (h : divide q n xs=true) :
    total xs = n ∧ ∀ x ∈ xs, x.2 ≤ x.1.units := by
  rw [exact] at h
  induction xs generalizing n with
  | nil => simp [SplitOf] at h; simp [h,total]
  | cons a xs ih =>
    rcases a with ⟨b,a⟩
    rw [SplitOf] at h
    obtain ⟨eq,u⟩ := ih _ h.2.2.2
    refine ⟨?_,?_⟩
    · change a+total xs=n
      omega
    · intro x m
      rcases List.mem_cons.mp m with rfl|v
      · exact h.2.1
      · exact u x v

def budget (p : Proposal) :=
  decide (0 < p.total) && (claims p).all (fun b =>
    b.conduct==.doAct && b.object==.money p.unit && decide (0 < b.units)) &&
    divide p.queue p.total p.rows

abbrev Marks := List (Person × Proposal)
def evidence (p : Proposal) (s : Marks) : Signatures :=
  (s.filter (fun a => a.2==p)).map (fun a => (a.1,claims p))

theorem trace (p s k) : (k,claims p) ∈ evidence p s ↔ (k,p) ∈ s := by
  simp only [evidence,List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq]
  exact ⟨fun ⟨⟨a,b⟩,⟨u,h⟩,m,_⟩ => by dsimp at h m; subst a b; exact u,
    fun h => ⟨_,⟨h,rfl⟩,rfl,True.intro⟩⟩

def accepted (p : Proposal) (s : Marks) :=
  budget p && agreed .alike p.debtor (claims p) (evidence p s)
theorem consent (p s) : accepted p s=true ↔
    0 < p.total ∧ (∀ b ∈ claims p, b.conduct=.doAct ∧ b.object=.money p.unit ∧ 0<b.units) ∧
    SplitOf p.queue p.total p.rows ∧ Stable (claims p) ∧
    (∃ x ∈ claims p, ∃ y ∈ claims p, x.creditor ≠ y.creditor) ∧
    ∀ b ∈ claims p, b.debtor=p.debtor ∧ b.creditor≠p.debtor ∧ (b.creditor,p) ∈ s ∧
      ∀ y ∈ claims p, b.object=y.object := by
  simp [accepted,budget,exact,agreed_iff,Collective,List.all_eq_true,trace,and_assoc]

def binds (p : Proposal) (s : Marks) (person : Person) :=
  accepted p s && (claims p).any (fun b => b.creditor==person)
theorem outside (p s person) : binds p s person=true ↔
    accepted p s=true ∧ ∃ b ∈ claims p, b.creditor=person := by
  simp [binds,List.any_eq_true]

theorem relative (p s) : binds p s p.debtor=false := by
  rw [←Bool.not_eq_true, outside,consent]
  rintro ⟨⟨_,_,_,_,_,k⟩,b,u,v⟩
  exact (k b u).2.1 v

end Dogma.Rank.Order.Pool
