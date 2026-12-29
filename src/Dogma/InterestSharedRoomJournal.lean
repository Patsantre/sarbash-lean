import Dogma.InterestSharedRoom






set_option autoImplicit false
namespace Dogma.FormerAccrual.SharedRoom
open Obligations.Surety (Receipt Component received Terms)

abbrev Journal := List (Item (Receipt Nat))

structure Demand where
  link : Personal.Amend.Chain.Parties
  amount : Nat
  oldTiming : Timing
  newTiming : Timing
  capital : Return := {}
  source : Personal.Routes.Source := .regular
  reply : Obligations.Surety.Reply := .notRequested
  direct : Nat := 0

def visible (f : File) (j : Journal) := j.filter fun e => decide (e.time.day ≤ f.loan.cut)
def entries (f : File) (j : Journal) := (visible f j).map Item.what

def Matches (f : File) (e : Item (Receipt Nat)) :=
  e.uid ≠ f.loan.first.key ∧ e.uid ≠ f.edit.row.version.key ∧
  e.deal = f.loan.link.loan ∧ e.what.debt = f.loan.link.loan ∧
  e.time.day = e.what.day ∧ f.loan.first.day ≤ e.time.day ∧ 0 < e.what.amount ∧
  e.what.part ≠ .principal ∧ (e.what.under = none ∨ e.what.under = some f.loan.link.security)

instance (f : File) (e : Item (Receipt Nat)) : Decidable (Matches f e) := by
  unfold Matches
  infer_instance

def check (f : File) (j : Journal) :=
  Trace.ordered (visible f j) && (visible f j).all (fun e => decide (Matches f e))

def Identified (f : File) (j : Journal) :=
  Trace.Admissible (visible f j) ∧ ∀ e ∈ j, e.time.day ≤ f.loan.cut → Matches f e

theorem check_iff (f : File) (j : Journal) : check f j = true ↔ Identified f j := by
  simp only [check,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,decide_eq_true_eq,
    Identified,visible,List.mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h e a b => h e ⟨a,b⟩,fun h e k => h e k.1 k.2⟩

def byD (f : File) (j : Journal) (c : Component) :=
  received (entries f j) f.loan.cut (fun r => decide (r.under = none) && decide (r.part = c))

def byP (f : File) (j : Journal) (c : Component) :=
  received (entries f j) f.loan.cut
    (fun r => decide (r.under = some f.loan.link.security) && decide (r.part = c))

def elsewhere (f : File) (j : Journal) :=
  received (entries f j) f.loan.cut
    (fun r => decide (r.under = some f.loan.link.security) && !decide (r.part = .interest))

def request (f : File) (d : Demand) (j : Journal) : Request :=
  {link := d.link, amount := d.amount, timing := d.oldTiming, capital := d.capital
   byDebtor := byD f j .interest, bySurety := byP f j .interest
   source := d.source, reply := d.reply, direct := d.direct}



def Fits (f : File) (j : Journal) (g : Ground) (c : Component) :=
  byD f j c + byP f j c ≤ face f g c ∧ byP f j c ≤ room f g c

instance (f : File) (j : Journal) (g : Ground) (c : Component) :
    Decidable (Fits f j g c) := by
  unfold Fits
  infer_instance

def supported (f : File) (j : Journal) (g : Ground) :=
  [Component.penalty,.damages,.courtCosts].all (fun c => decide (Fits f j g c))

def Supported (f : File) (j : Journal) (g : Ground) :=
  ∀ c, c ≠ Component.principal → c ≠ .interest →
    byD f j c + byP f j c ≤ face f g c ∧
    (byP f j c = 0 ∨ covers f c = true) ∧
    (g ≠ .blocked → byP f j c ≤ Personal.Volume.net (offered f) c) ∧
    (g = .blocked ∨ g = .retained → byP f j c ≤ Personal.Volume.net (prior f) c)

theorem supported_iff (f : File) (j : Journal) (g : Ground) :
    supported f j g = true ↔ Supported f j g := by
  simp only [supported,List.all_eq_true,decide_eq_true_eq,Fits,component,Supported]
  constructor
  · intro h c u v
    exact h c (by cases c <;> simp_all)
  · intro h c m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> exact h _ (by decide) (by decide)



def run (f : File) (d : Demand) (j : Journal) : List Answer :=
  if check f j then
    (assess f (request f d j) d.newTiming (elsewhere f j)).filter
      (fun a => supported f j a.ground)
  else []

theorem run_iff (f : File) (d : Demand) (j : Journal) (a : Answer) :
    a ∈ run f d j ↔ Identified f j ∧ Supported f j a.ground ∧
      Allowed f (request f d j) d.newTiming (elsewhere f j) a := by
  unfold run
  split
  · rename_i h
    rw [List.mem_filter,supported_iff,assess_iff,and_iff_right ((check_iff ..).mp h),and_comm]
  · rename_i h
    simp [← check_iff,h]

theorem applies (f : File) (d : Demand) (j : Journal) (g : Ground) (n : Nat) :
    (∃ a ∈ run f d j, a.ground = g ∧ n ≤ a.grant) ↔
    Identified f j ∧ Supported f j g ∧ History f (request f d j) (elsewhere f j) g ∧
    (0 < n → n ≤ d.amount ∧ Within f (request f d j) d.newTiming (elsewhere f j) g n) := by
  change _ ↔ Identified f j ∧ Supported f j g ∧ History f (request f d j) (elsewhere f j) g ∧
    (0 < n → n ≤ (request f d j).amount ∧ Within f (request f d j) d.newTiming (elsewhere f j) g n)
  rw [← attainable]
  simp only [run_iff,assess_iff]
  constructor
  · rintro ⟨a,⟨i,s,h⟩,rfl,p⟩
    exact ⟨i,s,a,h,rfl,p⟩
  · rintro ⟨i,s,a,h,rfl,p⟩
    exact ⟨a,⟨i,s,h⟩,rfl,p⟩



theorem against_original (f : File) (d : Demand) (j : Journal) (g : Ground) (n : Nat)
    (same : d.newTiming = d.oldTiming) :
    (∃ a ∈ run f d j, a.ground = g ∧ n ≤ a.grant) ↔
    Identified f j ∧ Supported f j g ∧
      (∃ a ∈ evaluate f (request f d j), a.ground = g ∧ n ≤ a.grant) ∧
      n + byP f j .interest + elsewhere f j ≤ 1000*f.loan.cap := by
  rw [applies,← original f (request f d j)]
  apply and_congr_right
  intro
  apply and_congr_right
  intro
  rw [same]
  exact (attainable f (request f d j) d.oldTiming (elsewhere f j) g n).symm.trans
    (expense_iff f (request f d j) d.oldTiming (elsewhere f j) g n)



private theorem partition (rs : List (Receipt Nat)) (cut : Nat) (u v : Receipt Nat → Bool) :
    received rs cut u = received rs cut (fun r => u r && v r) +
      received rs cut (fun r => u r && !v r) := by
  let step (s : Receipt Nat → Bool) (a : Nat) (r : Receipt Nat) :=
    if decide (r.day ≤ cut) && s r then a + r.amount else a
  let yes := fun r => u r && v r
  let no := fun r => u r && !v r
  suffices ∀ a b, rs.foldl (step u) (a+b) =
      rs.foldl (step yes) a + rs.foldl (step no) b from this 0 0
  induction rs with
  | nil => exact fun _ _ => rfl
  | cons r rs ih =>
    intro a b
    have e : step u (a+b) r = step yes a r + step no b r := by
      cases k : u r <;> cases l : v r <;> by_cases p : r.day ≤ cut <;>
        simp [step,yes,no,k,l,p] <;> omega
    simp only [List.foldl_cons,e]
    exact ih _ _

theorem spent (f : File) (j : Journal) :
    received (entries f j) f.loan.cut (fun r => decide (r.under = some f.loan.link.security)) =
      byP f j .interest + elsewhere f j :=
  partition _ _ (fun r => decide (r.under = some f.loan.link.security))
    (fun r => decide (r.part = .interest))



theorem balances (f : File) (d : Demand) (j : Journal) (a : Answer) (h : a ∈ run f d j)
    (s : Terms Nat Nat) (i : s.id = f.loan.link.security)
    (l : s.totalPaymentLimit = some (1000*f.loan.cap)) :
    ∃ left, s.remainingLimit f.loan.cut (entries f j) = some left ∧
      left + byP f j .interest + elsewhere f j = 1000*f.loan.cap ∧
      a.left.face + byD f j .interest + byP f j .interest =
        outstandingBase f d.capital a.ground ∧
      a.left.free = (if covers f .interest then
        min left (promisedBase f d.capital a.ground - byP f j .interest) else 0) ∧
      a.grant ≤ left := by
  obtain ⟨_,_,k⟩ := (run_iff ..).mp h
  have b := (bounds _ _ _ _ _ ((assess_iff ..).mpr k)).1
  obtain ⟨_,_,_,z,w,_⟩ := k
  simp only [request] at b w
  refine ⟨1000*f.loan.cap - (byP f j .interest + elsewhere f j),?_,by omega,z,?_,by omega⟩
  · simp only [Terms.remainingLimit,l,i,Option.map,spent]
  · cases c : covers f .interest <;> simp [c] at w ⊢ <;> omega



theorem protected_iff (f : File) (d : Demand) (j : Journal) (n : Nat) :
    (∃ a ∈ run f d j, a.debt = f.new ∧ a.basis = f.old ∧ n ≤ a.grant) ↔
    Identified f j ∧ Supported f j .retained ∧
    RecordOK f ∧ Authority f ∧ Documents f ∧
    Personal.Amend.FormerRate.Choice f.loan none f.edit.row false ∧
    ((∃ c, Growth f c) ∨ f.edit.row.otherHarm = true) ∧
    d.link = f.loan.link ∧ 0 < d.amount ∧ Proper f d.capital ∧
    byD f j .interest + byP f j .interest ≤ revisedEarned f d.capital ∧
    byP f j .interest ≤ priorEarned f d.capital ∧
    (byP f j .interest = 0 ∨ covers f .interest = true) ∧
    byP f j .interest + elsewhere f j ≤ 1000*f.loan.cap ∧
    (0 < n → n ≤ d.amount ∧ Within f (request f d j) d.newTiming (elsewhere f j) .retained n) := by
  have u : (∃ a ∈ run f d j, a.debt = f.new ∧ a.basis = f.old ∧ n ≤ a.grant) ↔
      ∃ a ∈ run f d j, a.ground = .retained ∧ n ≤ a.grant := by
    apply exists_congr
    intro a
    apply and_congr_right
    intro h
    have b := (assess_iff ..).mpr ((run_iff ..).mp h).2.2
    rw [← and_assoc,(editions _ _ _ _ _ b).2]
  rw [u,applies]
  simp only [History,Facts,Basis,Adversity,eligible,request,outstandingBase,promisedBase,
    and_assoc]
  simp
  intros
  omega

private theorem untouched (rs : List (Receipt Nat)) (cut : Nat) (p : Receipt Nat → Bool)
    (h : ∀ r ∈ rs, p r = false) : received rs cut p = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have z := h r (List.mem_cons_self ..)
    have k := ih (fun t b => h t (List.mem_cons_of_mem _ b))
    simpa only [received,List.foldl_cons,z,Bool.and_false,Bool.false_eq_true,if_false] using k



theorem interest_only (f : File) (d : Demand) (j : Journal) (ok : Identified f j)
    (same : d.newTiming = d.oldTiming) (one : ∀ r ∈ entries f j, r.part = .interest) :
    run f d j = evaluate f (request f d j) := by
  have x : elsewhere f j = 0 := by
    apply untouched
    intro r h
    simp [one r h]
  have s (g : Ground) : supported f j g = true := by
    apply (supported_iff ..).mpr
    intro c _ ne
    have u : byD f j c = 0 := by
      apply untouched
      intro r h
      simp [one r h,Ne.symm ne]
    have v : byP f j c = 0 := by
      apply untouched
      intro r h
      simp [one r h,Ne.symm ne]
    simp [u,v]
  rw [run,if_pos ((check_iff ..).mpr ok),x,same]
  rw [show d.oldTiming = (request f d j).timing from rfl,original]
  induction evaluate f (request f d j) with
  | nil => rfl
  | cons a as ih => rw [List.filter,s a.ground,ih]

end Dogma.FormerAccrual.SharedRoom
