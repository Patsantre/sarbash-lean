import Dogma.JoinedPayLedger
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset



def cut (f : Events) (p : Plan) (n : Nat) (s : Item Statement) :=
  debit (f.canPost p s f.testAt) n f.other.amount s.what.amount

def Permits (f : Events) (p : Plan) (n : Nat) (s : Item Statement) (x : Nat) :=
  Extent (f.Rule p s f.testAt) n f.other.amount s.what.amount x

theorem cut_iff (f : Events) (h : f.Admissible) (p n s x) :
    cut f p n s=x ↔ Permits f p n s x :=
  extent _ _ _ _ _ _ ((f.canPost_iff h p s _ (f.testDate h)).trans
    (f.rule h p s _ (f.testDate h)))

theorem capacity (f : Events) (h : f.Admissible) (p : Plan) (n : Nat) :
    cut f p n f.letter≤cut f p n (f.proposed p) ∧
    cut f p n (f.proposed p)≤n ∧ cut f p n (f.proposed p)≤f.other.amount ∧
    (0<cut f p n f.letter → f.letter.what.received=some f.testAt) := by
  have lim (s : Item Statement) := (account (f.canPost p s f.testAt) n f.other.amount 0 s.what.amount).2
  have accepted (pos : 0<cut f p n f.letter) : f.Permitted p f.letter f.testAt :=
    (f.canPost_iff h p _ _ (f.testDate h)).mp ((lim _).2.2.2 pos).1
  have possible := lim (f.proposed p)
  refine ⟨?_,possible.1,possible.2.1,?_⟩
  · by_cases pos : 0<cut f p n f.letter
    · have q := f.anyOpportunity h p (accepted pos)
      have k := (f.canPost_iff h p (f.proposed p) _ (f.testDate h)).mpr q
      have a : (f.proposed p).what.amount=f.other.amount := rfl
      have x : cut f p n f.letter≤n := (lim f.letter).1
      have y : cut f p n f.letter≤f.other.amount := (lim f.letter).2.1
      change _≤debit _ _ _ _
      rw [debit,if_pos k,a]
      exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨x,y⟩,y⟩
    · omega
  · intro pos
    have g := (f.rule h p f.letter _ (f.testDate h)).mp (accepted pos)
    rcases g with a|a <;> exact a.2.2.2.2.2.2.2.2.2.2.2.1

structure Reduction where
  available : Nat
  used : Nat
  reciprocal : Nat
  rest : Balance
  deriving Repr, DecidableEq

def settle (f : Events) (p : Plan) (b : Balance) : Reduction :=
  let m := cut f p b.openDebt f.letter
  ⟨cut f p b.openDebt (f.proposed p),m,f.other.amount-m,
    ⟨b.openDebt-m,insured p.toward b.openDebt b.secured m⟩⟩

def Setoff (f : Events) (p : Plan) (b : Balance) (u : Reduction) :=
  Permits f p b.openDebt (f.proposed p) u.available ∧
  Permits f p b.openDebt f.letter u.used ∧
  u.used+u.reciprocal=f.other.amount ∧
  u.used+u.rest.openDebt=b.openDebt ∧
  Priority p.toward b.openDebt b.secured u.used u.rest.secured

theorem safe (f : Events) (h : f.Admissible) (p : Plan) (b : Balance) (w : b.Safe) :
    let u := settle f p b
    u.used≤u.available ∧ u.available≤b.openDebt ∧ u.available≤f.other.amount ∧
    u.used+u.reciprocal=f.other.amount ∧ u.used+u.rest.openDebt=b.openDebt ∧
    u.rest.Safe := by
  obtain ⟨x,y,z,_⟩ := capacity f h p b.openDebt
  have lim := Nat.le_trans x y
  refine ⟨x,y,z,Nat.add_sub_of_le (Nat.le_trans x z),Nat.add_sub_of_le lim,?_⟩
  unfold Balance.Safe
  dsimp only [settle]
  unfold Balance.Safe at w
  cases p.toward <;> simp only [insured] <;> omega

theorem setoff_iff (f : Events) (h : f.Admissible) (p : Plan) (b : Balance) (w : b.Safe) (u) :
    settle f p b=u ↔ Setoff f p b u := by
  obtain ⟨a,v,_,x,y,_⟩ := safe f h p b w
  have z (s) : (settle f p b).rest.secured=s ↔
      Priority p.toward b.openDebt b.secured (settle f p b).used s :=
    allocation _ _ _ _ _ w (Nat.le_trans a v)
  constructor
  · rintro rfl
    exact ⟨(cut_iff f h ..).mp rfl,(cut_iff f h ..).mp rfl,x,y,(z _).mp rfl⟩
  · obtain ⟨ask,use,rem,⟨n,m⟩⟩ := u
    rintro ⟨q,j,k,r,l⟩
    have e : (settle f p b).available=ask := (cut_iff f h ..).mpr q
    have g : (settle f p b).used=use := (cut_iff f h ..).mpr j
    change use+rem=_ at k
    change use+n=_ at r
    change Priority p.toward b.openDebt b.secured use m at l
    subst ask;subst use
    have t := Nat.add_left_cancel (x.trans k.symm)
    have d := Nat.add_left_cancel (y.trans r.symm)
    have c := (z m).mpr l
    subst rem;subst n;subst m
    rfl

end Dogma.Joined.Payments
