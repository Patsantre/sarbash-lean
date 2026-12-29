import Dogma.TermRevisionLedger




set_option autoImplicit false
namespace Dogma.Unilateral.TermRevision

def uncharged : Measure := ⟨some .alter,0,0⟩




def calculate (v : Scale) (s : Scope) (x : File) : Option Measure :=
  if authorized v x && ready x then
    match x.p.charge with
    | .due f =>
      if !barred x && f.id != x.p.debt.key
      then old s x f else none
    | .silent | .gratis => some uncharged
  else none




theorem preserves (v s x f) (h : Mandate v x) (c : x.p.charge = .due f)
    (b : ¬ Ban x) (k : f.id ≠ x.p.debt.key) (u : Bound x ∨ Facts x) :
    calculate v s x =
      Fees.Terms.assess s x.q (text x.p f) (document x f) x.events x.account := by
  have no : barred x = false := Bool.eq_false_iff.mpr (mt (barred_iff x).mp b)
  change calculate v s x = old s x f
  by_cases r : ready x = true
  · simp [calculate,(authorized_iff ..).mpr h,r,c,no,k]
  · have bad := mt (ready_iff v x h).mpr r
    have absent : old s x f = none := by
      cases eq : old s x f with
      | none => rfl
      | some m => exact (bad ((old_iff v s x f m h u).mp eq).2.1).elim
    simp [calculate,(authorized_iff ..).mpr h,r,absent]

def Accounted (s : Scope) (x : File) (m : Measure) : Prop :=
  match x.p.charge with
  | .due f => ¬ Ban x ∧ f.id ≠ x.p.debt.key ∧ Admitted .notAll s x.q f ∧ Balance x f m
  | .silent | .gratis => m = uncharged

theorem calculate_iff (v s x m) :
    calculate v s x = some m ↔ Mandate v x ∧ Facts x ∧ Accounted s x m := by
  by_cases h : Mandate v x
  · have ok := (authorized_iff ..).mpr h
    by_cases a : Facts x
    · have r := (ready_iff v x h).mpr a
      cases c : x.p.charge with
      | silent | gratis =>
        simp [calculate,Accounted,c,ok,h,a,r,eq_comm (a:=m)]
      | due f =>
        simp [calculate,Accounted,ok,h,a,r,c,← barred_iff]
        split
        · next g => simp [g,old_iff v s x f m h (.inr a),a]
        · next g => exact iff_of_false (by intro r; cases r) (fun t => g ⟨t.1,t.2.1⟩)
    · have skip := mt (ready_iff v x h).mp a
      simp [calculate,ok,skip,a]
  · have bad := mt (authorized_iff v x).mp h
    simp [calculate,bad,h]

structure Report where
  wording : Option Clause
  prohibited : Bool
  measure : Option Measure
  revised : Option State
  deriving Repr, DecidableEq

def evaluate (v : Scale) (s : Scope) (x : File) : Report :=
  let result := calculate v s x
  ⟨if endorsed x then some x.p.charge else none, barred x, result,
   result.bind fun m => if m.effect == some Act.alter then some x.next else none⟩

theorem wording_iff (v s x c) :
    (evaluate v s x).wording = some c ↔ Signed x ∧ x.p.charge = c := by
  simp [evaluate,endorsed_iff]

theorem prohibition_iff (v s x) :
    (evaluate v s x).prohibited = true ↔ Ban x := barred_iff x


def PriceMet (s : Scope) (x : File) : Prop :=
  match x.p.charge with
  | .due f => ¬ Ban x ∧ f.id ≠ x.p.debt.key ∧ Admitted .notAll s x.q f ∧
      ∃ n, Received (obligation f) x.account.day x.log.paid n ∧
        (f.when = .onExit ∨ f.amount ≤ n)
  | .silent | .gratis => True

theorem price_iff (s x) :
    (∃ m, Accounted s x m ∧ m.effect = some .alter) ↔ PriceMet s x := by
  cases c : x.p.charge with
  | silent | gratis => simp [Accounted,PriceMet,c,uncharged]
  | due f =>
    simp only [Accounted,PriceMet,c]
    constructor
    · rintro ⟨m,⟨b,k,a,n,p,e,_⟩,j⟩
      refine ⟨b,k,a,n,p,?_⟩
      rw [j] at e
      split at e
      · assumption
      · contradiction
    · rintro ⟨b,k,a,n,p,w⟩
      exact ⟨⟨some .alter,f.amount-n,n-f.amount⟩,⟨b,k,a,n,p,by simp [w],rfl,rfl⟩,rfl⟩

theorem effect_iff (v s x y) :
    (evaluate v s x).revised = some y ↔
      (∃ m, calculate v s x = some m ∧ m.effect = some .alter) ∧ y = x.next := by
  cases h : calculate v s x with
  | none => simp [evaluate,h]
  | some m => simp [evaluate,h,eq_comm (a:=y)]

theorem revision_iff (v s x y) :
    (evaluate v s x).revised = some y ↔
      Mandate v x ∧ Facts x ∧ PriceMet s x ∧ y = x.next := by
  rw [effect_iff, ← price_iff]
  simp only [calculate_iff]
  exact ⟨fun ⟨⟨m,⟨a,b,c⟩,e⟩,r⟩ => ⟨a,b,⟨m,c,e⟩,r⟩,
    fun ⟨a,b,⟨m,c,e⟩,r⟩ => ⟨⟨m,⟨a,b,c⟩,e⟩,r⟩⟩

theorem noCharge_iff (v s x y) (c : x.p.charge = .silent ∨ x.p.charge = .gratis) :
    (evaluate v s x).revised = some y ↔ Mandate v x ∧ Facts x ∧ y = x.next := by
  rcases c with h|h <;> simp [revision_iff,PriceMet,h]



theorem noFallback (v s x f) (c : x.p.charge = .due f) (b : Ban x) :
    (evaluate v s x).measure = none ∧ (evaluate v s x).revised = none := by
  simp [evaluate,calculate,c,(barred_iff x).mpr b]



def Conclusion (v : Scale) (s : Scope) (x : File) (r : Report) :=
  (∀ c, r.wording = some c ↔ Signed x ∧ x.p.charge = c) ∧
  (r.prohibited = true ↔ Ban x) ∧
  (∀ m, r.measure = some m ↔ Mandate v x ∧ Facts x ∧ Accounted s x m) ∧
  (∀ y, r.revised = some y ↔ Mandate v x ∧ Facts x ∧ PriceMet s x ∧ y = x.next)

theorem report_iff (v s x r) : evaluate v s x = r ↔ Conclusion v s x r := by
  have extOpt {α : Type} (a b : Option α)
      (h : ∀ n, a = some n ↔ b = some n) : a = b := by
    cases a with
    | some n => exact ((h n).mp rfl).symm
    | none =>
      cases b with
      | none => rfl
      | some n => exact (h n).mpr rfl
  have extReport (a b : Report) (c : a.wording = b.wording)
      (d : a.prohibited = b.prohibited) (m : a.measure = b.measure)
      (y : a.revised = b.revised) : a = b := by
    cases a; cases b
    exact Report.mk.injEq .. |>.mpr ⟨c,d,m,y⟩
  constructor
  · rintro rfl
    exact ⟨wording_iff v s x,prohibition_iff v s x,calculate_iff v s x,revision_iff v s x⟩
  · rintro ⟨c,d,m,y⟩
    apply extReport
    · exact extOpt _ _ fun k => (wording_iff ..).trans (c k).symm
    · exact Bool.eq_iff_iff.mpr ((prohibition_iff ..).trans d.symm)
    · exact extOpt _ _ fun k => (calculate_iff v s x k).trans (m k).symm
    · exact extOpt _ _ fun k => (revision_iff ..).trans (y k).symm



theorem limits (v s x y) (h : (evaluate v s x).revised = some y) :
    Power .notAll x.q x.p.source ∧ y ≠ x.p.current ∧
    (y.days ≠ x.p.current.days → InRange v x.p.limits x.p.current y.days) ∧
    (y.trigger ≠ x.p.current.trigger → y.trigger ∈ x.p.limits.events) ∧
    (y.days ≠ x.p.current.days → y.trigger ≠ x.p.current.trigger → x.p.limits.together = true) := by
  obtain ⟨a,_,_,rfl⟩ := (revision_iff ..).mp h
  refine ⟨a.2.2.2.2.1,different v x a,?_⟩
  have ok := a.2.2.2.2.2
  unfold File.next
  cases e : x.letter.edit <;> rw [e] at ok
  · exact ⟨fun _ => ok,fun ne => (ne rfl).elim,fun _ ne => (ne rfl).elim⟩
  · exact ⟨fun ne => (ne rfl).elim,fun _ => ok.2,fun ne => (ne rfl).elim⟩
  · exact ⟨fun _ => ok.2.1,fun _ => ok.2.2.2,fun _ _ => ok.1⟩


theorem originalEvent (v s x y k) (h : (evaluate v s x).revised = some y)
    (oldKey : x.p.current.trigger = some k) :
    ∃ e ∈ x.events, e.deal = x.q.c.deal ∧ e.what = (x.q.c.first.id,k) ∧
      x.signed.time.earlier e.time = true ∧ e.time.earlier x.letter.notice.time = true :=
  (witness x ((revision_iff ..).mp h).2.1).2.2.2 k oldKey

end Dogma.Unilateral.TermRevision
