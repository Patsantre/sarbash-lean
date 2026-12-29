import Dogma.FormerAccrualDemand






set_option autoImplicit false
namespace Dogma.FormerAccrual.SharedRoom
open Personal hiding File
open Personal.Amend.FormerRate (Choice)

def due (t : Timing) (last cut : Nat) := t = .daily ∨ last ≤ cut
instance (t : Timing) (last cut : Nat) : Decidable (due t last cut) := by
  unfold due
  infer_instance


def ready (f : File) (q : Request) (t : Timing) (g : Ground) :=
  due (if g = .blocked then q.timing else t) (current f g).edition.price.due f.loan.cut ∧
  due (if g = .blocked ∨ g = .retained then q.timing else t)
    (backing f g).edition.price.due f.loan.cut
instance (f : File) (q : Request) (t : Timing) (g : Ground) : Decidable (ready f q t g) := by
  unfold ready
  infer_instance

theorem same_time (f : File) (q : Request) (g : Ground) :
    ready f q q.timing g ↔ ripe f q g := by
  simp only [ready,due,ripe,ite_self]
  exact ⟨fun ⟨h,k⟩ => h.elim Or.inl (fun a => k.elim Or.inl (fun b => .inr ⟨a,b⟩)),
    fun h => h.elim (fun a => ⟨.inl a,.inl a⟩) (fun a => ⟨.inr a.1,.inr a.2⟩)⟩



def reserve (f : File) (q : Request) (x : Nat) (g : Ground) : Routes.Position :=
  let z := startBalance f q g
  {z with free := min (1000*f.loan.cap - x) z.free}

theorem posted (f : File) (q : Request) (x : Nat) (g : Ground) (z : Routes.Position) :
    receipts (reserve f q x g) q = some z ↔
    z.face + q.byDebtor + q.bySurety = outstandingBase f q.capital g ∧
    z.free + q.bySurety = (if covers f .interest then
      min (1000*f.loan.cap - x) (promisedBase f q.capital g) else 0) := by
  rw [receipts_iff]
  cases h : covers f .interest <;> simp [reserve,startBalance,h] <;> omega

def offer (f : File) (q : Request) (t : Timing) (g : Ground) (z : Routes.Position) : Answer :=
  let m := if ready f q t g then
    Routes.seek q.source q.reply (.together .uncovered) q.direct z.face z.free else 0
  ⟨g,current f g,backing f g,z,m,min q.amount m⟩

def assess (f : File) (q : Request) (t : Timing) (x : Nat) : List Answer :=
  if eligible f q ∧ x ≤ 1000*f.loan.cap then
    (grounds f).bind fun g =>
      match receipts (reserve f q x g) q with
      | none => []
      | some z => [offer f q t g z]
  else []


theorem original (f : File) (q : Request) :
    assess f q q.timing 0 = evaluate f q := by
  have a (g : Ground) : reserve f q 0 g = startBalance f q g := by
    simp only [reserve]
    rw [Nat.sub_zero, Nat.min_eq_right (show (startBalance f q g).free ≤ 1000*f.loan.cap by
      simp only [startBalance]; split <;> omega)]
  have b (g : Ground) (z : Routes.Position) : offer f q q.timing g z = FormerAccrual.quote f q g z := by
    simp only [offer,FormerAccrual.quote,capacity,same_time]
  simp only [assess,evaluate,Nat.zero_le,and_true,a,b]
  rfl



def History (f : File) (q : Request) (x : Nat) (g : Ground) :=
  Facts f q g ∧ q.bySurety + x ≤ 1000*f.loan.cap

theorem history_iff (f : File) (q : Request) (x : Nat) (g : Ground) :
    History f q x g ↔ g ∈ grounds f ∧ eligible f q ∧ x ≤ 1000*f.loan.cap ∧
      ∃ z, receipts (reserve f q x g) q = some z := by
  rw [History,branch_iff]
  simp only [receipts_iff,reserve]
  constructor
  · rintro ⟨⟨a,b,z,h,k⟩,l⟩
    refine ⟨a,b,by omega,⟨z.face,min (1000*f.loan.cap-x) (startBalance f q g).free - q.bySurety⟩,
      h,?_⟩
    simp only
    omega
  · rintro ⟨a,b,u,z,h,k⟩
    refine ⟨⟨a,b,⟨z.face,(startBalance f q g).free - q.bySurety⟩,h,?_⟩,by omega⟩
    simp only
    omega



def Within (f : File) (q : Request) (t : Timing) (x : Nat) (g : Ground) (n : Nat) :=
  ready f q t g ∧ covers f .interest = true ∧
  n + q.bySurety + x ≤ 1000*f.loan.cap ∧
  n + q.bySurety ≤ promisedBase f q.capital g ∧
  n + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g ∧
  (q.source = .regular ∨
    ((q.reply = .refused ∨ q.reply = .reasonableTimeExpired) ∧
      n + q.direct + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g))

theorem amount_iff (f : File) (q : Request) (t : Timing) (x : Nat) (g : Ground)
    (z : Routes.Position) (h : receipts (reserve f q x g) q = some z) (n : Nat) (p : 0 < n) :
    n ≤ (offer f q t g z).available ↔ Within f q t x g n := by
  obtain ⟨a,b⟩ := (posted ..).mp h
  have u : n ≤ z.free ↔ covers f .interest = true ∧
      n + q.bySurety + x ≤ 1000*f.loan.cap ∧ n + q.bySurety ≤ promisedBase f q.capital g := by
    cases c : covers f .interest <;> simp [c] at b ⊢ <;> omega
  have v : n ≤ z.face ↔ n + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g := by omega
  have w : n + q.direct ≤ z.face ↔
      n + q.direct + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g := by omega
  by_cases r : ready f q t g
  · simp only [offer,if_pos r,Routes.bound _ _ _ _ _ _ _ p]
    simp [Within,r,u,v,w,and_assoc]
  · simp [offer,Within,r,Nat.ne_of_gt p]

private theorem member (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer) :
    a ∈ assess f q t x ↔ (eligible f q ∧ x ≤ 1000*f.loan.cap) ∧
    ∃ g ∈ grounds f, ∃ z, receipts (reserve f q x g) q = some z ∧ offer f q t g z = a := by
  unfold assess
  split
  · rename_i h
    rw [Joint.collect,and_iff_right h]
    apply exists_congr
    intro g
    apply and_congr_right
    intro
    cases receipts (reserve f q x g) q <;> simp [eq_comm]
  · rename_i h
    simp [h]



def Allowed (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer) :=
  History f q x a.ground ∧ a.debt = current f a.ground ∧ a.basis = backing f a.ground ∧
  a.left.face + q.byDebtor + q.bySurety = outstandingBase f q.capital a.ground ∧
  a.left.free + q.bySurety = (if covers f .interest then
    min (1000*f.loan.cap - x) (promisedBase f q.capital a.ground) else 0) ∧
  (∀ n, 0 < n → (n ≤ a.available ↔ Within f q t x a.ground n)) ∧
  a.grant ≤ q.amount ∧ a.grant ≤ a.available ∧ (a.grant = q.amount ∨ a.grant = a.available)

private theorem thresholds (m k : Nat) (h : ∀ n, 0 < n → (n ≤ m ↔ n ≤ k)) : m = k := by
  have a := h m
  have b := h k
  omega

theorem assess_iff (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer) :
    a ∈ assess f q t x ↔ Allowed f q t x a := by
  rw [member]
  constructor
  · rintro ⟨⟨i,c⟩,g,y,z,p,rfl⟩
    obtain ⟨d,s⟩ := (posted ..).mp p
    refine ⟨(history_iff ..).mpr ⟨y,i,c,z,p⟩,rfl,rfl,d,s,amount_iff f q t x g z p,?_⟩
    simp only [offer]
    omega
  · rcases a with ⟨g,r,b,z,m,n⟩
    simp only [Allowed]
    rintro ⟨k,rfl,rfl,d,s,e,j⟩
    obtain ⟨y,i,c,_⟩ := (history_iff ..).mp k
    have p := (posted f q x g z).mpr ⟨d,s⟩
    have v : m = (offer f q t g z).available :=
      thresholds _ _ fun u l => (e u l).trans (amount_iff f q t x g z p u l).symm
    refine ⟨⟨i,c⟩,g,y,z,p,?_⟩
    simp only [offer,Answer.mk.injEq] at v ⊢
    exact ⟨trivial,trivial,trivial,trivial,v.symm,by omega⟩

theorem grant_iff (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer)
    (h : a ∈ assess f q t x) (n : Nat) (pos : 0 < n) :
    n ≤ a.grant ↔ n ≤ q.amount ∧ Within f q t x a.ground n := by
  obtain ⟨_,_,_,_,_,e,r⟩ := (assess_iff ..).mp h
  rw [← e n pos]
  omega


theorem attainable (f : File) (q : Request) (t : Timing) (x : Nat) (g : Ground) (n : Nat) :
    (∃ a ∈ assess f q t x, a.ground = g ∧ n ≤ a.grant) ↔
    History f q x g ∧ (0 < n → n ≤ q.amount ∧ Within f q t x g n) := by
  constructor
  · rintro ⟨a,h,rfl,k⟩
    exact ⟨((assess_iff ..).mp h).1,fun p => (grant_iff _ _ _ _ _ h n p).mp k⟩
  · rintro ⟨r,v⟩
    obtain ⟨y,i,c,z,p⟩ := (history_iff ..).mp r
    have h : offer f q t g z ∈ assess f q t x :=
      (member ..).mpr ⟨⟨i,c⟩,g,y,z,p,rfl⟩
    refine ⟨_,h,rfl,?_⟩
    by_cases l : 0 < n
    · exact (grant_iff _ _ _ _ _ h n l).mpr (v l)
    omega



theorem expense_iff (f : File) (q : Request) (t : Timing) (x : Nat) (g : Ground) (n : Nat) :
    (∃ a ∈ assess f q t x, a.ground = g ∧ n ≤ a.grant) ↔
    (∃ a ∈ assess f q t 0, a.ground = g ∧ n ≤ a.grant) ∧
      n + q.bySurety + x ≤ 1000*f.loan.cap := by
  rw [attainable,attainable]
  simp only [History,Within,Nat.add_zero]
  constructor
  · rintro ⟨⟨k,l⟩,u⟩
    refine ⟨⟨⟨k,by omega⟩,?_⟩,?_⟩
    · intro p
      obtain ⟨m,r,c,v,s⟩ := u p
      exact ⟨m,r,c,by omega,s⟩
    · by_cases p : 0 < n
      · exact (u p).2.2.2.1
      omega
  · rintro ⟨⟨⟨k,_⟩,u⟩,l⟩
    refine ⟨⟨k,by omega⟩,?_⟩
    intro p
    obtain ⟨m,r,c,_,s⟩ := u p
    exact ⟨m,r,c,l,s⟩

theorem editions (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer)
    (h : a ∈ assess f q t x) :
    debtor f = some a.debt ∧ (a.debt = f.new ∧ a.basis = f.old ↔ a.ground = .retained) := by
  obtain ⟨k,d,b,_⟩ := (assess_iff ..).mp h
  have ne : f.old ≠ f.new :=
    fun e => k.1.1.2.2.1 (congrArg (fun u => u.edition.key) e)
  rw [d,b]
  refine ⟨coherent _ _ ((history_iff ..).mp k).1,?_⟩
  cases a.ground <;> simp [current,backing,ne,Ne.symm ne]



theorem retained (f : File) (q : Request) (t : Timing) (x n : Nat) (p : 0 < n) :
    (∃ a ∈ assess f q t x, a.debt = f.new ∧ a.basis = f.old ∧ n ≤ a.grant) ↔
    RecordOK f ∧ Authority f ∧ Documents f ∧ Choice f.loan none f.edit.row false ∧
    ((∃ c, Growth f c) ∨ f.edit.row.otherHarm = true) ∧ eligible f q ∧ n ≤ q.amount ∧
    due t f.new.edition.price.due f.loan.cut ∧ due q.timing f.old.edition.price.due f.loan.cut ∧
    covers f .interest = true ∧ n + q.bySurety + x ≤ 1000*f.loan.cap ∧
    n + q.bySurety ≤ priorEarned f q.capital ∧
    n + q.byDebtor + q.bySurety ≤ revisedEarned f q.capital ∧
    (q.source = .regular ∨ ((q.reply = .refused ∨ q.reply = .reasonableTimeExpired) ∧
      n + q.direct + q.byDebtor + q.bySurety ≤ revisedEarned f q.capital)) := by
  have v : (∃ a ∈ assess f q t x, a.debt = f.new ∧ a.basis = f.old ∧ n ≤ a.grant) ↔
      ∃ a ∈ assess f q t x, a.ground = .retained ∧ n ≤ a.grant := by
    apply exists_congr
    intro a
    apply and_congr_right
    intro h
    rw [← and_assoc,(editions _ _ _ _ _ h).2]
  rw [v,attainable]
  have u : (History f q x .retained ∧
      (0 < n → n ≤ q.amount ∧ Within f q t x .retained n)) ↔
      RecordOK f ∧ Basis f .retained ∧ eligible f q ∧
        n ≤ q.amount ∧ Within f q t x .retained n := by
    constructor
    · rintro ⟨⟨⟨r,b,i,_⟩,_⟩,s⟩
      exact ⟨r,b,i,s p⟩
    · rintro ⟨r,b,i,j,k⟩
      refine ⟨?_,fun _ => ⟨j,k⟩⟩
      obtain ⟨_,c,l,m,d,_⟩ := k
      exact ⟨⟨r,b,i,by omega,by omega,by omega,.inr c⟩,by omega⟩
  rw [u]
  simp [Basis,Adversity,Within,ready,current,backing,promisedBase,outstandingBase,and_assoc]

theorem bounds (f : File) (q : Request) (t : Timing) (x : Nat) (a : Answer)
    (h : a ∈ assess f q t x) :
    a.grant + q.bySurety + x ≤ 1000*f.loan.cap ∧
    a.grant + q.bySurety ≤ promisedBase f q.capital a.ground ∧
    a.grant + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital a.ground := by
  by_cases p : 0 < a.grant
  · obtain ⟨_,_,c,k,d,_⟩ := ((grant_iff _ _ _ _ _ h _ p).mp (Nat.le_refl _)).2
    exact ⟨c,k,d⟩
  obtain ⟨⟨_,_,_,d,_,k,_⟩,c⟩ := ((assess_iff ..).mp h).1
  omega

end Dogma.FormerAccrual.SharedRoom
