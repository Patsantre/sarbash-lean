import EqDBounds
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
set_option maxHeartbeats 800000



abbrev Selection := EventId → Option Claim
def CreditedAt (a : Answer) (cs : Selection) : Prop :=
  ∀ id c, cs id = some c → a.review id c.path = .ok c ∧ c.path.pool = .credited
def RefundAt (a : Answer) (fs : Selection) : Prop :=
  ∀ id f, fs id = some f → a.review id .refund = .ok f
def counted (cs : Selection) (l : Line) : Nat :=
  match cs l.event.id with
  | none => 0
  | some c => c.due + c.recovered

theorem totalLe {g h : Line → Nat} (ls : List Line) (each : ∀ l ∈ ls, g l ≤ h l) :
    total g ls ≤ total h ls := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons l ls ih =>
    exact Nat.add_le_add (each l (List.mem_cons_self ..))
      (ih (fun x hx => each x (List.mem_cons_of_mem _ hx)))

theorem sameCosts {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {x y : Line} (hx : x ∈ a.book.entries) (hy : y ∈ a.book.entries)
    (hid : x.event.id = y.event.id) :
    x.credited = y.credited ∧ x.excess = y.excess := by
  have both (p : Pool) := (one_credit ((graph _ _).mp ok).money hx p).symm.trans
    ((congrArg (fun id => a.book.cost id p) hid).trans (one_credit ((graph _ _).mp ok).money hy p))
  exact ⟨by simpa only [Line.cost,ite_true] using both .credited,
         by simpa only [Line.cost,ite_true] using both .excess⟩



theorem allSources {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {cs fs : Selection} (chosen : CreditedAt a cs) (returns : RefundAt a fs) :
    let principal := total (counted cs) a.book.entries
    let refunds := total (counted fs) a.book.entries
    a.book.remaining + principal ≤ i.raw.terms.principal ∧
    refunds ≤ a.book.excess ∧ principal + refunds ≤ a.book.cash + a.book.offset ∧
    ∀ id, occurrences id a.book.ids ≤ 1 := by
  have credit : total (counted cs) a.book.entries ≤ a.book.credited := by
    apply totalLe
    intro l mem
    unfold counted
    split
    · exact Nat.zero_le _
    rename_i c selected
    obtain ⟨r,p⟩ := chosen _ c selected
    obtain ⟨line,_,inside,same,_,bound,sum,_⟩ := backed r p
    rw [sum,← (sameCosts ok inside mem same).1]
    exact bound
  have back : total (counted fs) a.book.entries ≤ a.book.excess := by
    apply totalLe
    intro l mem
    unfold counted
    split
    · exact Nat.zero_le _
    rename_i f selected
    obtain ⟨line,look,_,_,_,_,zero,due,_⟩ := refundOnly ok (returns _ f selected)
    obtain ⟨inside,same⟩ := findSource look
    rw [zero,Nat.add_zero,due,(sameCosts ok inside mem same).2]
    exact Nat.le_refl _
  have run := (graph _ _).mp ok
  have termsEq := ((Timeline.prepare_iff _ _).mp run.prepared).2.2
  have key : i.raw.terms = a.h.terms :=
    (congrArg History.terms termsEq : (Timeline.project i.raw).terms = a.h.terms)
  obtain ⟨bal,parts,_⟩ := Ledger.balance run.money
  exact ⟨by rw [key,← bal]; exact Nat.add_le_add_left credit _,
         back,Nat.le_trans (Nat.add_le_add credit back) (Nat.le_of_eq parts),
         (evaluate_sound run.money).1.once⟩

end Compare.D
