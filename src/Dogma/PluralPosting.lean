import Dogma.PluralMail
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Plural.External
open Active



def pool (c : Case) (d k : Person) (w : Wire) :=
  (fromAll c || w.what.giver==d) && (toAll c || w.what.recipient==k)
def entries (x : History) (d k : Person) :=
  (wires x).filter (pool x.c d k)

theorem inPool (x d k w) : w∈entries x d k ↔ w∈x.cash ∧ w.deal=(file x.c).deal ∧
    w.time.through x.asOf=true ∧ w.what.forKey=(file x.c).key ∧
    (fromAll x.c=true ∨ w.what.giver=d) ∧ (toAll x.c=true ∨ w.what.recipient=k) := by
  simp [entries,List.mem_filter,inFile,pool,and_assoc]

theorem ordered (x d k) (v : Valid x) : Trace.Admissible (entries x d k) :=
  Trace.ordered_subset v.2.2.2.2.2.1 _

theorem unique (x d k w z) (v : Valid x) (a : w∈entries x d k) (b : z∈entries x d k)
    (e : w.uid=z.uid) : w=z :=
  Trace.unique_id (ordered _ _ _ v) a b e

def paid (x : History) (w : Wire) :=
  if allows x w=some true then w.what.units else 0

def received (x : History) : List Wire → Nat
  | [] => 0
  | w::ws => paid x w + received x ws
def gross : List Wire → Nat
  | [] => 0
  | w::ws => w.what.units + gross ws

def settled (x : History) (n : Nat) (w : Wire) := n==0 || (allows x w).isSome
def certain (x : History) : Nat → List Wire → Bool
  | _,[] => true
  | n,w::ws => settled x n w && certain x (n-paid x w) ws



theorem emptyDebt (x ws) : certain x 0 ws=true := by
  induction ws <;> simp_all [certain,settled]

theorem receivedJoin (x ws ys) : received x (ws++ys)=received x ws+received x ys := by
  induction ws <;> simp_all [received,Nat.add_assoc]

theorem sequence (x ws ys n) :
    certain x n (ws++ys)=true ↔ certain x n ws=true ∧ certain x (n-received x ws) ys=true := by
  induction ws generalizing n with
  | nil => simp [certain,received]
  | cons w ws ih => simp [certain,received,ih,Nat.sub_sub,and_assoc]

theorem resolved (x n ws) : certain x n ws=true ↔
    ∀ before w tail,ws=before++w::tail → received x before<n → ∃ b,allows x w=some b := by
  constructor
  · rintro h before w tail rfl lt
    have s := ((sequence ..).mp h).2
    have t : n-received x before ≠ 0 := by omega
    simp only [certain,Bool.and_eq_true] at s
    cases a : allows x w <;> simp_all [settled]
  induction ws generalizing n with
  | nil => exact fun _ => rfl
  | cons w ws ih =>
    intro h
    rw [certain,Bool.and_eq_true]
    constructor
    · by_cases p : n=0
      · simp [settled,p]
      obtain ⟨b,a⟩ := h [] w ws rfl (by simp [received];omega)
      simp [settled,a]
    · apply ih
      rintro before e tail rfl lt
      exact h (w::before) e tail rfl (by simp [received];omega)



structure Line where
  source : Wire
  amount : Nat
  deriving DecidableEq,Repr

def post (x : History) : Nat → List Wire → List Line
  | _,[] => []
  | n,w::ws =>
    let z := min n (paid x w)
    let rest := post x (n-paid x w) ws
    if z=0 then rest else ⟨w,z⟩::rest

def total : List Line → Nat
  | [] => 0
  | e::es => e.amount + total es

theorem sumPaid (x n ws) : total (post x n ws)=min n (received x ws) := by
  induction ws generalizing n with
  | nil => simp [post,total,received]
  | cons w ws ih =>
    simp only [post,received]
    split <;> simp only [total,ih] <;> omega

theorem applied (x n ws e) : e∈post x n ws ↔ ∃ before tail,ws=before++e.source::tail ∧
    allows x e.source=some true ∧ e.amount=min (n-received x before) e.source.what.units ∧
      0<e.amount := by
  have start (w : Wire) (k : Nat) (es : List Wire) : e∈post x k (w::es) ↔
      (w=e.source ∧ allows x e.source=some true ∧
        e.amount=min k e.source.what.units ∧ 0<e.amount) ∨ e∈post x (k-paid x w) es := by
    simp only [post]
    split
    · next h =>
      refine ⟨Or.inr,?_⟩
      rintro (⟨rfl,b,r,t⟩ | u)
      · simp [paid,b] at h;omega
      · exact u
    · next h =>
      rw [List.mem_cons]
      apply or_congr_left
      have a : allows x w=some true := by
        by_cases k1 : allows x w=some true
        · exact k1
        · simp [paid,k1] at h
      simp only [show paid x w=w.what.units by simp [paid,a]] at h ⊢
      constructor
      · rintro rfl
        exact ⟨rfl,a,rfl,Nat.pos_of_ne_zero h⟩
      · rintro ⟨rfl,_,u,_⟩
        cases e
        simp_all
  induction ws generalizing n with
  | nil =>
    constructor
    · simp [post]
    · rintro ⟨_|⟨_,_⟩,_,h,_⟩ <;> cases h
  | cons w ws ih =>
    simp only [start,ih]
    constructor
    · rintro (⟨rfl,a,b,c⟩|⟨ys,zs,u,a,b,c⟩)
      · exact ⟨[],ws,rfl,a,by simpa [received] using b,c⟩
      · exact ⟨w::ys,zs,by simp [u],a,by simpa [received,Nat.sub_sub] using b,c⟩
    · rintro ⟨_|⟨p,ys⟩,zs,u,a,b,c⟩
      · simp only [List.nil_append,List.cons.injEq] at u
        exact .inl ⟨u.1,a,by simpa [received] using b,c⟩
      · simp only [List.cons_append,List.cons.injEq] at u
        obtain ⟨rfl,u⟩ := u
        exact .inr ⟨ys,zs,u,a,by simpa [received,Nat.sub_sub] using b,c⟩

end Dogma.Plural.External
