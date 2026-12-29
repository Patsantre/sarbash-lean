import Dogma.OtherSetoffWindow
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft




def write (b : Book) (n : Nat) :=
  let d := b.claims
  { b with claims := {d with notice := {d.notice with
      what := {d.notice.what with amount := n}}}}

def bound (b : Book) := min b.claims.passive.b.units b.claims.active.b.units

theorem normalize (v b s k p n) (h : p ∈ preview v (write b n) .sent s k) :
    0 < p.balance.net ∧ p.balance.net ≤ bound b ∧
    p ∈ preview v (write b p.balance.net) .sent s k := by
  have a := (amounts _ _ _ _ _ _ h).2.1
  change p.balance.net = min (bound b) n at a
  have j : p.balance.net ≤ bound b := by rw [a]; exact Nat.min_le_left _ _
  obtain ⟨⟨r,i,l,t,x,d,g,z,u,c,e⟩,w,y⟩ := (preview_iff ..).mp h
  have pos : 0 < p.balance.net := by
    obtain ⟨m,mpos,_,_,_,_,net,_⟩ := u
    rw [e]
    change 0 < x.net
    omega
  refine ⟨pos,j,(preview_iff ..).mpr ?_⟩
  have same : amount (write b p.balance.net).claims = amount (write b n).claims :=
    (Nat.min_eq_right j).trans a
  have equal : scenario (write b p.balance.net).claims k .sent s t =
      scenario (write b n).claims k .sent s t := by
    simp only [scenario,same]; rfl
  have good : Identified (write b p.balance.net).claims := by
    obtain ⟨a,b,c,d,e,f,g,h,i,j,_⟩ := i
    exact ⟨a,b,c,d,e,f,g,h,i,j,pos⟩
  have charge : Consumed (sheet (write b p.balance.net).claims).start x
      (write b p.balance.net).claims.notice.what.amount := by
    rw [← consume_iff]
    rw [← consume_iff] at u
    have cut : min (bound b) p.balance.net = min (bound b) n :=
      (Nat.min_eq_right j).trans a
    simp only [close,sheet,Assets.start,write] at u ⊢
    unfold bound at cut
    rw [cut]; exact u
  refine ⟨⟨r,good,l,t,x,d,?_,?_,charge,?_,e⟩,w,y⟩
  · unfold Review; rw [equal]; exact g
  · unfold Power; unfold Basis; rw [equal,same]; exact z
  · unfold Basis; rw [equal]; exact c

def positive : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: positive n

theorem positive_iff (u n) : n ∈ positive u ↔ 0 < n ∧ n ≤ u := by
  induction u with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨p,q⟩; omega
  | succ u ih => rw [positive,List.mem_cons,ih]; omega



def forAmount (v : Reading) (b : Book) (s : Size) (n : Nat) :=
  if 0 < n ∧ n ≤ bound b then future v (write b n) s else []

def list (v : Reading) (b : Book) (s : Size) :=
  (positive (bound b)).bind (forAmount v b s)

def Possible (v : Reading) (b : Book) (s : Size) (p : Plan) :=
  b.claims.notice.what.received = none ∧
  ∃ n k cut, b.claims.notice.time.earlier k = true ∧
    answer v (write b n) k p ∈ report v (delivered (write b n) k) .sent s cut

theorem possible_iff (v b s p) : Possible v b s p ↔
    ∃ n k, b.claims.notice.time.earlier k = true ∧ p ∈ preview v (write b n) .sent s k := by
  constructor
  · rintro ⟨r,n,k,cut,t,h⟩
    exact ⟨n,k,t,((realized v (write b n) .sent s k p cut).mpr ⟨r,h⟩).1⟩
  rintro ⟨n,k,t,h⟩
  have g := (realized v (write b n) .sent s k p (effect v (write b n) k)).mp
    ⟨h,by simp [Moment.through]⟩
  exact ⟨g.1,n,k,_,t,g.2⟩

theorem exact_iff (v b s n p) : p ∈ forAmount v b s n ↔
    Possible v b s p ∧ p.balance.net = n := by
  rw [possible_iff,forAmount]
  constructor
  · split
    · rename_i h
      intro m
      obtain ⟨k,t,r⟩ := (future_iff ..).mp m
      exact ⟨⟨n,k,t,r⟩,(amounts _ _ _ _ _ _ r).2.1.trans (Nat.min_eq_right h.2)⟩
    · intro h; cases h
  rintro ⟨⟨cap,k,t,m⟩,rfl⟩
  have q := normalize _ _ _ _ _ _ m
  rw [if_pos ⟨q.1,q.2.1⟩,future_iff]
  exact ⟨k,t,q.2.2⟩

theorem list_iff (v b s p) : p ∈ list v b s ↔ Possible v b s p := by
  rw [list,Joint.collect]
  constructor
  · rintro ⟨n,_,m⟩
    exact ((exact_iff ..).mp m).1
  intro h
  obtain ⟨n,k,_,m⟩ := (possible_iff ..).mp h
  have u := normalize _ _ _ _ _ _ m
  exact ⟨_,(positive_iff ..).mpr ⟨u.1,u.2.1⟩,(exact_iff ..).mpr ⟨h,rfl⟩⟩

end Dogma.Offset.Delegated.Terms.Prospect.Draft
