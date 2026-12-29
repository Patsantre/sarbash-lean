import Dogma.ChargeIdentity
set_option autoImplicit false
namespace Dogma.Interest.Compound.Series
open Components



structure OrderAt where
  bill : Key
  when : Moment
  applicable : Bool
  deriving Repr, DecidableEq

def next (v : View) (c : Contract) (b : Bond) (after : Moment) (s : Parts) (xs : List Ticket) :
    List OrderAt → Option (Parts × List Ticket)
  | [] => some (s,xs)
  | a::ds =>
    if after.earlier a.when then
      (move v c a.applicable b a.when s xs a.bill).bind fun z =>
        next v c b a.when z.1 z.2 ds
    else none

def settle (v c b cut s xs ds) :=
  if opening b cut s xs then next v c b cut s xs ds else none

theorem step (v c b d s xs a ds u ys) :
    next v c b d s xs (a::ds)=some (u,ys) ↔
      d.earlier a.when=true ∧ ∃ t zs, move v c a.applicable b a.when s xs a.bill=some (t,zs) ∧
        next v c b a.when t zs ds=some (u,ys) := by
  cases h : d.earlier a.when <;> simp [next,h,Option.bind_eq_some]

  exact ⟨fun ⟨⟨t,zs⟩,w,j⟩ => ⟨t,zs,w,j⟩,fun ⟨t,zs,w,j⟩ => ⟨(t,zs),w,j⟩⟩

def Single : List Key → Prop
  | [] => True
  | k::ks => k ∉ ks ∧ Single ks

theorem ledger (v c b d s xs ds u ys) (h : next v c b d s xs ds=some (u,ys)) :
    s.capital+s.charge=u.capital+u.charge ∧
    (∀ e ∈ ys, e ∈ xs ∧ e.what.bill ∉ ds.map OrderAt.bill) ∧
    (∀ k ∈ ds.map OrderAt.bill, ∃ e ∈ xs, e.what.bill=k) ∧ Single (ds.map OrderAt.bill) := by
  induction ds generalizing d s xs with
  | nil => simp [next] at h; obtain ⟨rfl,rfl⟩ := h; simp [Single]
  | cons a ds ih =>
    obtain ⟨_,t,zs,w,j⟩ := (step ..).mp h
    obtain ⟨q,mem,used,uniq⟩ := ih _ _ _ j
    have mass := (chargeRemaining _ _ _ _ _ _ _ _ _ _ w).2
    have no := (removed _ _ _ _ _ _ _ _ _ _ w).1
    obtain ⟨_,e,he,ek,_,rfl⟩ := (move_iff ..).mp w
    refine ⟨mass.symm.trans q,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hy,notin⟩ := mem x hx
      exact ⟨(List.mem_filter.mp hy).1,by simp [no x hy,notin]⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact ⟨e,he,ek⟩
      obtain ⟨z,g,f⟩ := used k tail
      exact ⟨z,(List.mem_filter.mp g).1,f⟩
    · refine ⟨?_,uniq⟩
      intro hx
      obtain ⟨x,a1,a2⟩ := used _ hx
      exact no _ a1 a2

theorem once (v c b d s xs ds u ys) (h : settle v c b d s xs ds=some (u,ys)) :
    s.capital=b.units ∧ b.units+s.charge=u.capital+u.charge ∧
    Single (ds.map OrderAt.bill) ∧ ∀ e ∈ ys, e.what.bill ∉ ds.map OrderAt.bill := by
  unfold settle at h
  split at h
  · rename_i ok
    have cap : s.capital=b.units := eq_of_beq ((Bool.and_eq_true ..).mp ok).2
    obtain ⟨q,r,_,u'⟩ := ledger _ _ _ _ _ _ _ _ _ h
    exact ⟨cap,cap ▸ q,u',fun e j => (r e j).2⟩
  cases h



def continueAt (v c b cut s xs old) (stated : Parts × List Ticket) (more : List OrderAt) :=
  if settle v c b cut s xs old=some stated then settle v c b cut s xs (old++more) else none

theorem continued (v c b cut s xs old stated more z) :
    continueAt v c b cut s xs old stated more=some z ↔
    settle v c b cut s xs old=some stated ∧ settle v c b cut s xs (old++more)=some z := by
  unfold continueAt
  split <;> simp_all

theorem apart (xs ys : List Key) (ok : Single (xs++ys)) :
    ∀ k ∈ xs, k ∉ ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change Single (a :: (xs++ys)) at ok
    intro k h
    rcases List.mem_cons.mp h with rfl|m
    · exact fun j => ok.1 (List.mem_append_of_mem_right _ j)
    · exact ih ok.2 k m

theorem usedOnce (v c b cut s xs old stated more u ys)
    (h : continueAt v c b cut s xs old stated more=some (u,ys)) :
    b.basis=.agreement ∧ 0<b.units ∧
    ∀ k ∈ old.map OrderAt.bill, k ∉ more.map OrderAt.bill := by
  have a := ((continued ..).mp h).2
  have k := (once _ _ _ _ _ _ _ _ _ a).2.2.1
  rw [List.map_append] at k
  unfold settle at a
  split at a
  · rename_i g
    obtain ⟨p,q⟩ := contractual _ _ _ _ ((Bool.and_eq_true ..).mp g).1
    exact ⟨p,q,apart _ _ k⟩
  · contradiction

def decision (k p : Nat) : OrderAt := ⟨k,⟨5,p⟩,true⟩
def run := settle .contract commercial (Amount.loan 100) ⟨5,0⟩ accrued [one,two]
theorem casesBook :
    run [decision 41 1,decision 42 2]=some (⟨0,0,110,0⟩,[]) ∧
    run [decision 42 1,decision 41 2]=some (⟨0,0,110,0⟩,[]) ∧
    run [decision 41 1,decision 42 2,decision 41 3]=none ∧
    run [decision 41 1,decision 42 1]=none ∧
    run [decision 41 2,decision 42 1]=none ∧
    run [decision 41 0]=none ∧ run [decision 43 1]=none := by
  repeat' first | apply And.intro | rfl
def substitute (g : Ground) (c : Contract) :=
  let b := {Amount.loan 100 with basis:=g}
  let amend := fun (q : Ticket) => {q with what:={q.what with original:=b}}
  settle .contract c b ⟨5,0⟩ accrued [amend one,amend two] [decision 41 1]

def rest := Parts.mk 0 5 105 0
def again (v : Ticket) (i : Nat) :=
  continueAt .contract commercial (Amount.loan 100) ⟨5,0⟩ accrued [one,two]
    [decision 41 1] (rest,[v]) [decision i 2]

theorem changedGround :
    substitute .agreement deposit=some (rest,[two]) ∧
    substitute .agreement commercial=some (rest,[two]) ∧
    substitute .injury deposit=none ∧ substitute .injury commercial=none ∧
    substitute .restitution commercial=none ∧
    (move .contract commercial true (Amount.loan 100) ⟨5,2⟩ rest [one] 41).isSome=true ∧
    again one 41=none ∧ again two 41=none ∧ again one 42=none ∧
    again two 42=some (⟨0,0,110,0⟩,[]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.Compound.Series
