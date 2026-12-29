import Dogma.ReleaseAcceptance
set_option autoImplicit false
namespace Dogma.Redress.Release.JointAnswer




structure Terms where
  rule : Rule
  scope : Evidence
  penalty : Nat
  damages : Nat
  deriving Repr, DecidableEq

def compatible (s : Terms) (f : Accepted.File) :=
  let fits := fun k n => (Accepted.parts f f.decision.time k).all
      (fun e => e.what.fullAmount == n && decide (0 < n))
  fits .penalty s.penalty && fits .damages s.damages

def Specified (s : Terms) (f : Accepted.File) :=
  (∀ e ∈ Accepted.parts f f.decision.time .penalty,
      e.what.fullAmount = s.penalty ∧ 0 < s.penalty) ∧
  (∀ e ∈ Accepted.parts f f.decision.time .damages,
      e.what.fullAmount = s.damages ∧ 0 < s.damages)

theorem compatible_iff (s f) : compatible s f = true ↔ Specified s f := by
  simp [compatible, Specified, List.all_eq_true]

private theorem listed (es : List (Item Accepted.Sum)) (n : Nat)
    (h : ∀ e ∈ es, e.what.fullAmount = n ∧ 0 < n) : Accepted.agrees es = true := by
  cases es with
  | nil => rfl
  | cons a es =>
    have eq := (h a (by simp)).1
    rw [Accepted.agrees,List.all_eq_true]
    intro e m
    obtain ⟨u,v⟩ := h e m
    simp [Accepted.assessed,eq,u,v]

theorem agreed (s f) (h : Specified s f) : agreedCharges f = true :=
  (Bool.and_eq_true ..).mpr ⟨listed _ _ h.1,listed _ _ h.2⟩




def accountFile (s : Terms) (f : Accepted.File) : File :=
  {saleWithFault f with arrangement:=s.rule, coverage:=s.scope, fine:=s.penalty, separateLoss:=s.damages}

private def post (f : Accepted.File) (a : Item Accepted.Sum) : Item Delivery :=
  ⟨a.uid,a.deal,a.time,⟨awardKey f a.what.name,a.what.payer,
    a.what.recipient,.money 1,a.what.paid⟩⟩

private theorem orderedMap (f : Accepted.File) (es : List (Item Accepted.Sum))
    (h : Trace.Admissible es) : Trace.Admissible (es.map (post f)) := by
  induction h with
  | nil => exact .nil
  | cons a xs _ sep ih =>
    refine .cons _ _ ih ?_
    intro b m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
    exact sep c hc

theorem posted (f t) (h : Accepted.Frame f t) : Trace.Admissible (intoLedger f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,_⟩ := h
  exact orderedMap f _ (Trace.ordered_subset a (Accepted.relevant f f.decision.time))

theorem permitted (s f t) (h : Accepted.Frame f t) :
    Permitted (accountFile s f) f.decision.time (intoLedger f) := by
  have b := posted f t h
  obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := h
  have add (k : Nat) (hn : 0 < k) : f.order.claim.key ≠ f.order.claim.key + k :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right hn)
  simp [Permitted,accountFile,saleWithFault,Moment.through,a,awardKey,b,add 1 (by decide),add 16 (by decide),add 17 (by decide)]

def book (s : Terms) (f : Accepted.File) :=
  ledger (accountFile s f) f.decision.time (intoLedger f)

private theorem sameVol (s f key n m t es) :
    volume (component (accountFile s f) key n) t es =
    volume (component (saleWithFault f) key m) t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold volume
    rw [ih]
    rfl

theorem exactMoney (s f) :
    book s f = ⟨s.penalty,s.damages,
      Accepted.total (Accepted.parts f f.decision.time .penalty),
      Accepted.total (Accepted.parts f f.decision.time .damages)⟩ := by
  have p := congrArg Ledger.forFine (sameAmounts f)
  have d := congrArg Ledger.forLoss (sameAmounts f)
  simp only [book,ledger]
  rw [sameVol s f _ _ (chargeOf f .penalty),sameVol s f _ _ (chargeOf f .damages)]
  exact congr (congrArg (Ledger.mk s.penalty s.damages) p) d

end Dogma.Redress.Release.JointAnswer
