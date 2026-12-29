import Dogma.MeansSeveral
import Dogma.MeansCalled



set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Several.Joint
open Offset
structure Hearing (w : Called.Calendar) (f : File) (n : Nat) (s : Register.Ledger) : Prop where
  verified : Verified f
  heard : Called.Admission w f.docket f.time n
  posted : Posted f s
  coherent : Coherent f s
theorem bounds {w : Called.Calendar} {f : File} {n : Nat} {s : Register.Ledger}
    (b : Hearing w f n s) : n ≤ f.main.b.units ∧ used f s ≤ f.main.b.units := by
  have q := (conservation f b.verified s b.posted).1
  exact ⟨(Called.amountBound b.heard).1, Nat.le.intro (by rw [Nat.add_comm]; exact q)⟩

def run (w : Called.Calendar) (v : Means.Reading) (f : File) : Option Outcome := do
  if check f then
    let n ← Called.pre w f.docket f.time
    let s ← f.ledger
    if budgets f s then some (output v f n s) else none
  else none

theorem run_iff (w : Called.Calendar) (v : Means.Reading) (f : File) (r : Outcome) :
    run w v f=some r ↔ ∃ n s, Hearing w f n s ∧ output v f n s=r := by
  unfold run
  cases h : check f with
  | false =>
    constructor
    · intro k; cases k
    · rintro ⟨_,_,b,_⟩
      exact (Bool.false_ne_true (h.symm.trans ((check_iff _).mpr b.verified))).elim
  | true =>
    have a := (check_iff _).mp h
    simp only [if_true,bind,Option.bind_eq_some,Called.pre_iff,ledger_iff f a]
    constructor
    · rintro ⟨n,g,s,j,t⟩
      split at t
      · rename_i ok
        exact ⟨n,s,⟨a,g,j,(budgets_iff ..).mp ok⟩,Option.some.inj t⟩
      · cases t
    · rintro ⟨n,s,b,rfl⟩
      exact ⟨n,b.heard,s,b.posted,by rw [if_pos ((budgets_iff ..).mpr b.coherent)]⟩

theorem limits_iff {w : Called.Calendar} (v : Means.Reading) {f : File} {n : Nat} {s : Register.Ledger}
    (b : Hearing w f n s) (z : Nat) :
    (output v f n s).limits.allows z=true ↔
    ∃ x, Remaining f n s x ∧ min f.docket.relation.bound (access v x (maximum f s))=z :=
  fixedForm _ _ _ _ _ _ _ (bounds b).1 (bounds b).2




theorem correspondence (w : Called.Calendar) (v : Means.Reading) (f : File) (cash net left n m z : Nat) :
    (∃ r, run w v f=some r ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧ r.gate=n ∧
      r.available=m ∧ r.limits.allows z=true) ↔
    ∃ s, Hearing w f n s ∧ s.money f.main.b.key=cash ∧ s.offset f.main.b.key=net ∧
      left+(cash+net)=f.main.b.units ∧ Plan f s m ∧ (∀ q, Plan f s q → q ≤ m) ∧
      ∃ x, Remaining f n s x ∧ min f.docket.relation.bound (access v x m)=z := by
  constructor
  · rintro ⟨r,k,u,w,l,g,a,e⟩
    obtain ⟨p,s,b,rfl⟩ := (run_iff ..).mp k
    simp only [output] at u w l g a
    subst cash net left n m
    have best := (greatest f s _).mp rfl
    exact ⟨s,b,rfl,rfl,(conservation f b.verified s b.posted).1,best.1,best.2,
      (limits_iff v b z).mp e⟩
  · rintro ⟨s,b,rfl,rfl,paid,k,g,x,c,e⟩
    have eq := (greatest f s m).mpr ⟨k,g⟩
    rw [eq] at e
    have bal := (conservation f b.verified s b.posted).1
    unfold Register.used at bal
    exact ⟨_,(run_iff w v f _).mpr ⟨n,s,b,rfl⟩,rfl,rfl,Nat.add_right_cancel (bal.trans paid.symm),
      rfl,eq.symm,(limits_iff v b z).mpr ⟨x,c,e⟩⟩

theorem intact (w : Called.Calendar) (v : Means.Reading) (f : File) (r : Outcome) (ok : run w v f=some r) :
    r.left+(r.cash+r.net)=f.main.b.units ∧ r.available ≤ r.left ∧
    (∃ z, r.limits.allows z=true) ∧
    ∀ z, r.limits.allows z=true → z ≤ r.left ∧ z ≤ r.gate ∧ z ≤ f.docket.relation.bound := by
  obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp ok
  have bal := (conservation f b.verified s b.posted).1
  obtain ⟨d,p⟩ := bounds b
  refine ⟨bal,Nat.min_le_left ..,?_,?_⟩
  · have h := (live _ _ _ 0 d p).1
    exact ⟨_,(limits_iff v b _).mpr ⟨_,h,rfl⟩⟩
  · intro z q
    have l := notSpent v _ _ _ _ _ _ z d p q
    change z ≤ Register.room s f.main ∧ z ≤ n ∧ _
    unfold used at l
    omega

def examine (w : Called.Calendar) (v : Means.Reading) (f : File) :=
  (run w v f).map fun r => Evidence.conclude (ends r.limits) (answerAt f.demand.what.amount)



theorem answers (w : Called.Calendar) (v : Means.Reading) (f : File) (e : Evidence) (ok : examine w v f=some e)
    (a : Bool) :
    e.allows a=true ↔ ∃ n s x, Hearing w f n s ∧ Remaining f n s x ∧
      (a=true ↔ Allowed v f s x f.demand.what.amount) := by
  obtain ⟨r,j,rfl⟩ := Option.map_eq_some'.mp ok
  rw [Evidence.conclude_iff,ends_iff]
  constructor
  · rintro ⟨z,y,h⟩
    obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp j
    obtain ⟨x,m,rfl⟩ := (limits_iff v b _).mp y
    have pos := b.verified.link.2.2.2.2.2.2.1
    exact ⟨n,s,x,b,m,by rw [allowed_iff _ _ _ _ _ pos,←h,answerAt,decide_eq_true_eq]⟩
  · rintro ⟨n,s,x,b,m,y⟩
    have eq := Option.some.inj (j.symm.trans ((run_iff w v f _).mpr ⟨n,s,b,rfl⟩))
    rw [eq]
    refine ⟨_,(limits_iff v b _).mpr ⟨x,m,rfl⟩,?_⟩
    rw [allowed_iff _ _ _ _ _ b.verified.link.2.2.2.2.2.2.1] at y
    cases a <;> simp [answerAt] at y ⊢ <;> exact y

theorem fixed (w v) (f : File) (h : Called.fixed f.docket=true) :
    run w v f=Several.run v f ∧ examine w v f=Several.examine v f := by
  simp only [examine,Several.examine,run,Several.run,Called.fixedCase w f.docket f.time h, and_self]

theorem before (w v f r) (ok : run w v f=some r)
    (h : ¬ Called.Reached w f.docket f.time) :
    r.gate=0 ∧ ∀ z, r.limits.allows z=true → z=0 := by
  have zr : r.gate=0 := by
    obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp ok
    change n=0
    apply Classical.byContradiction
    intro p
    exact h (Called.onTime b.heard (Nat.pos_of_ne_zero p)).1
  refine ⟨zr,?_⟩
  intro z a
  have k := ((intact _ _ _ _ ok).2.2.2 z a).2.1
  omega

theorem covered (w v f r) (ok : run w v f=some r)
    (q : r.left≤r.available) : ∀ z, r.limits.allows z=true → z=0 := by
  intro z a
  obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp ok
  obtain ⟨x,c,rfl⟩ := (limits_iff v b z).mp a
  apply barrier
  apply (plan_iff ..).mpr
  change Register.room s f.main ≤ maximum f s at q
  have g := (conservation f b.verified s b.posted).1
  apply Nat.le_trans _ q
  unfold Remaining Course used at c
  omega
end Dogma.Secondary.Means.Instant.Several.Joint
