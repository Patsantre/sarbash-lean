import Dogma.RightBeforeSuretyFacts




set_option autoImplicit false

namespace Dogma.Personal.RightBeforeSurety
open Plea Promise

inductive Obstacle where
  | exchange
  | limitation
  deriving Repr, DecidableEq

inductive Finding where
  | inactive
  | doubtful (reason : Obstacle)
  | supported
  deriving Repr, DecidableEq



def candidate (f : Input) (n : Nat) :=
  delayed f && decide (0 < n ∧ n ≤ debt f)

def Ready (f : Input) (n : Nat) :=
  born f=true ∧ 0<n ∧ paid f + n ≤ price f ∧
  f.sale.dueDay < f.cut.day ∧ ¬ Prevented f

theorem candidate_iff (f n) : candidate f n=true ↔ Ready f n := by
  simp only [candidate,Bool.and_eq_true,delayed_iff,decide_eq_true_eq,Ready]
  constructor
  · rintro ⟨⟨o,t,p⟩,pos,h⟩
    have e : debt f=price f-paid f := by rw [debt,if_pos o.1]; rfl
    exact ⟨o.1,pos,by omega,t,p⟩
  rintro ⟨b,pos,h,t,p⟩
  have e : debt f=price f-paid f := by rw [debt,if_pos b]; rfl
  exact ⟨⟨(outstanding_iff f).mp (by omega),t,p⟩,pos,by omega⟩




def inspect (f : Input) (n : Nat) : Option Finding :=
  if valid f then
    some (if candidate f n then
      if court f n=some .pass then
        if timeBar f then .doubtful .limitation else .supported
      else .doubtful .exchange
    else .inactive)
  else none

def Reading (f : Input) (n : Nat) : Finding → Prop
  | .inactive => ¬ Ready f n
  | .doubtful .exchange => Ready f n ∧ accepted f < paid f + n
  | .doubtful .limitation => Ready f n ∧ paid f + n ≤ accepted f ∧ Opposed f
  | .supported => Ready f n ∧ paid f + n ≤ accepted f ∧ ¬ Opposed f

theorem invalid_iff (f n) : inspect f n=none ↔ ¬ Facts f := by
  cases h : valid f <;> simp [inspect,← valid_iff,h]

theorem inspect_iff (f n a) :
    inspect f n=some a ↔ Facts f ∧ Reading f n a := by
  by_cases h : Facts f
  · rw [inspect,if_pos ((valid_iff f).mpr h)]
    by_cases r : Ready f n
    · rw [if_pos ((candidate_iff ..).mpr r),court_result f n h r.2.2.2.1 r.2.1 r.2.2.1]
      by_cases e : paid f + n ≤ accepted f
      · rw [if_pos e]
        cases t : timeBar f <;> cases a with
        | doubtful why => cases why <;> simp [Reading,h,r,e,← timeBar_iff,t,Nat.not_lt_of_ge e]
        | _ => simp [Reading,h,r,e,← timeBar_iff,t]
      · rw [if_neg e]
        cases a with
        | doubtful why => cases why <;> simp [Reading,h,r,e,Nat.lt_of_not_ge e]
        | _ => simp [Reading,h,r,e]
    · rw [if_neg (mt (candidate_iff ..).mp r)]
      cases a with
      | doubtful why => cases why <;> simp [Reading,h,r]
      | _ => simp [Reading,h,r]
  · simp [(invalid_iff f n).mpr h,h]



def Ground (f : Input) (n : Nat) :=
  Facts f ∧ born f=true ∧ 0<n ∧ f.sale.dueDay < f.cut.day ∧
  ¬ Prevented f ∧ ¬ Opposed f ∧
  ∃ p g, Received (cash f) f.cut (tape f) p ∧
    Received (Bargain.goods f.sale) f.cut (tape f) g ∧
    p+n ≤ price f ∧ p+n ≤ g * unitCost f

theorem supported_iff (f n) : inspect f n=some .supported ↔ Ground f n := by
  simp only [inspect_iff,Reading,Ready,Ground,← received_iff,exists_eq_left',paid,accepted]
  constructor
  · rintro ⟨v,⟨b,q,m,t,k⟩,e,w⟩
    exact ⟨v,b,q,t,k,w,_,_,rfl,rfl,m,e⟩
  rintro ⟨v,b,q,t,k,w,_,_,rfl,rfl,m,e⟩
  exact ⟨v,⟨b,q,m,t,k⟩,e,w⟩



theorem survives_iff (f n) :
    inspect f n=some .supported ↔
    Facts f ∧ delayed f=true ∧ 0<n ∧ n ≤ debt f ∧ court f n=some .pass ∧ ¬ Opposed f := by
  rw [inspect_iff]
  constructor
  · rintro ⟨v,r,e,k⟩
    have a := (candidate_iff ..).mpr r
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at a
    exact ⟨v,a.1,a.2.1,a.2.2,by rw [court_result f n v r.2.2.2.1 r.2.1 r.2.2.1,if_pos e],k⟩
  rintro ⟨v,d,p,h,j,k⟩
  have r := (candidate_iff f n).mp
    ((Bool.and_eq_true ..).mpr ⟨d,decide_eq_true ⟨p,h⟩⟩)
  rw [court_result f n v r.2.2.2.1 r.2.1 r.2.2.1] at j
  refine ⟨v,r,?_,k⟩
  split at j
  · assumption
  · cases j



theorem refusal_iff (f n) :
    inspect f n=some (.doubtful .exchange) ↔
    Facts f ∧ delayed f=true ∧ 0<n ∧ n ≤ debt f ∧ court f n=some .insufficient := by
  have h : (delayed f=true ∧ 0<n ∧ n ≤ debt f) ↔ Ready f n := by
    rw [← candidate_iff,candidate,Bool.and_eq_true,decide_eq_true_eq]
  rw [inspect_iff]
  constructor
  · rintro ⟨v,r,g⟩
    obtain ⟨a,b,c⟩ := h.mpr r
    exact ⟨v,a,b,c,by rw [court_result f n v r.2.2.2.1 r.2.1 r.2.2.1,
      if_neg (Nat.not_le_of_gt g)]⟩
  rintro ⟨v,a,b,c,j⟩
  have r := h.mp ⟨a,b,c⟩
  rw [court_result f n v r.2.2.2.1 r.2.1 r.2.2.1] at j
  refine ⟨v,r,Nat.lt_of_not_ge fun u => ?_⟩
  rw [if_pos u] at j
  cases j

theorem doubtful_balance (f n why) (d : inspect f n=some (.doubtful why)) :
    0<n ∧ n ≤ debt f ∧ Outstanding f ∧ due f=true ∧ delayed f=true := by
  have r : Ready f n := by
    cases why <;> exact ((inspect_iff ..).mp d).2.1
  have z := (candidate_iff ..).mpr r
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at z
  exact ⟨z.2.1,z.2.2,((delayed_iff _).mp z.1).1,
    (Bool.and_eq_true ..).mpr ⟨r.1,decide_eq_true (Nat.le_of_lt r.2.2.2.1)⟩,z.1⟩



def portion (f : Input) (n : Nat) : DebtBalance :=
  ⟨⟨cash f,f.sale.record.terms.concluded,
      if inspect f n=some .supported then some f.cut else none⟩,cash f,
    f.sale.record.terms.currency,n,.principal⟩

theorem default_iff (f n u) :
    (portion f n).file.defaultAt=some u ↔ Ground f n ∧ u=f.cut := by
  by_cases h : Ground f n <;> simp [portion,supported_iff,h,eq_comm (a:=u)]



def Coverage (f : Input) (c : Cover) (n : Nat) :=
  Within c ⟨⟨cash f,f.sale.record.terms.concluded,some f.cut⟩,
    cash f,f.sale.record.terms.currency,n,.principal⟩ f.cut

theorem coverage_iff (f c n) (g : Ground f n) :
    Within c (portion f n) f.cut ↔ Coverage f c n := by
  simp only [portion,Coverage,if_pos ((supported_iff ..).mpr g)]

def separate (f : Input) (c : Cover) :=
  c.guaranty.route=.solidary ∧ c.guaranty.id≠f.sale.record.terms.priceKey ∧
    c.guaranty.id≠f.sale.record.terms.articleKey

instance (f : Input) (c : Cover) : Decidable (separate f c) := by
  unfold separate
  infer_instance



def claim (f : Input) (c : Cover) (n : Nat) : Option Suit :=
  if separate f c then
    (recover c (portion f n) f.cut).filter (fun q => q.qty==n)
  else none

def address (f : Input) (c : Cover) (n : Nat) : Suit :=
  ⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,
    (cash f).key,.money f.sale.record.terms.currency,n⟩

def Room (c : Cover) (n : Nat) :=
  ∀ k, c.guaranty.totalPaymentLimit=some k → c.spent+n ≤ k

theorem room_iff (c : Cover) (x t n) (pos : 0<n) :
    amount (prepare c x t) n=n ↔ Room c n := by
  cases k : c.guaranty.totalPaymentLimit <;> simp [amount,prepare,Room,k] <;> omega

theorem claim_iff (f c n q) :
    claim f c n=some q ↔ Ground f n ∧ separate f c ∧
      Coverage f c n ∧ Room c n ∧ q=address f c n := by
  have filter (v : Option Suit) : v.filter (fun r => r.qty==n)=some q ↔
      v=some q ∧ q.qty=n := by
    cases v with
    | none => simp [Option.filter]
    | some r =>
      by_cases h : r.qty=n
      · simp [Option.filter,h]
        exact fun u => u ▸ h
      simp [Option.filter,h]
      exact fun u => u ▸ h
  unfold claim
  split
  · next sep =>
    rw [filter,recover_iff]
    constructor
    · rintro ⟨⟨w,_,rfl⟩,e⟩
      obtain ⟨u,defAt,_⟩ := w.2.2.2.1
      have g := ((default_iff ..).mp defAt).1
      change amount (prepare c (portion f n) f.cut) n=n at e
      exact ⟨g,sep,(coverage_iff f c n g).mp w,(room_iff _ _ _ _ g.2.2.1).mp e,
        by rw [show (portion f n).due=n from rfl,e];rfl⟩
    rintro ⟨g,_,w,k,rfl⟩
    have pos := g.2.2.1
    have eq := (room_iff c (portion f n) f.cut n pos).mpr k
    rw [show (portion f n).due=n from rfl,eq]
    exact ⟨⟨(coverage_iff f c n g).mpr w,pos,rfl⟩,rfl⟩
  · next h =>
    exact iff_of_false (by simp) fun k => h k.2.1

theorem doubtful_limit (f c n why) (d : inspect f n=some (.doubtful why)) :
    claim f c n=none := by
  cases h : claim f c n with
  | none => rfl
  | some q =>
    have g := (supported_iff ..).mpr ((claim_iff ..).mp h).1
    rw [d] at g
    cases g

end Dogma.Personal.RightBeforeSurety
