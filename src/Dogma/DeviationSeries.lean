import Dogma.DeviationPriceLoss




set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice.Series
open DeviationBasis Redress.ExchangeFile

def lines (h : Story) := shown (original h) h.cut
def obligation (h : Story) (x : Harm) := duty (original h) x

def verified (h : Story) (x : Harm) (e : Item Exit) :=
  let b := obligation h x
  let xs := lines h
  clear h b (fullStay h e) && linkedTo (original h) x && timeTest (original h) x h.cut &&
  decide (0<x.amount ∧ x.received≤x.amount) && Trace.ordered xs &&
  xs.all (fun p => p.what.forKey != x.id ||
    (b.direct p && decide (0<p.what.units) && x.lossAt.earlier p.time &&
      p.time.through x.settledAt)) &&
  (x.received==0 || xs.any (fun p => b.direct p && p.time==x.settledAt)) &&
  volume b h.cut (paidSince (original h) x h.cut)==x.received

def Checked (h : Story) (x : Harm) (e : Item Exit) :=
  let b := obligation h x
  let xs := lines h
  Common h b (fullStay h e) ∧ linkedTo (original h) x=true ∧
  timeTest (original h) x h.cut=true ∧ 0<x.amount ∧ x.received≤x.amount ∧
  Trace.Admissible xs ∧
  (∀ p ∈ xs, p.what.forKey ≠ x.id ∨
    Qualifies b p ∧ 0<p.what.units ∧ x.lossAt.earlier p.time=true ∧
    p.time.through x.settledAt=true) ∧
  (x.received=0 ∨ ∃ p ∈ xs, Qualifies b p ∧ p.time=x.settledAt) ∧
  Received b h.cut (paidSince (original h) x h.cut) x.received

theorem verified_iff (h x e) : verified h x e=true ↔ Checked h x e := by
  simp only [verified,Checked,Bool.and_eq_true,Bool.or_eq_true,clear_iff,decide_eq_true_eq,
    Trace.ordered_iff,List.all_eq_true,List.any_eq_true,direct_iff,bne_iff_ne,beq_iff_eq,
    ←received_iff,and_assoc]

theorem lastSeen (h x e) (k : Checked h x e) (p : 0<x.received) :
    ∃ a ∈ lines h, Qualifies (obligation h x) a ∧ a.time=x.settledAt ∧
      ∀ b ∈ lines h, Qualifies (obligation h x) b →
        b.time.through a.time=true ∧ (b.time=a.time → b=a) := by
  obtain ⟨_,_,_,_,_,tr,all,m,_⟩ := k
  obtain ⟨a,i,w,t⟩ := m.resolve_left (Nat.ne_of_gt p)
  have key : (obligation h x).key=x.id := rfl
  refine ⟨a,i,w,t,?_⟩
  intro b j c
  have u := (all b j).resolve_left (fun v => v (c.2.1.trans key))
  rw [t]
  refine ⟨u.2.2.2,?_⟩
  intro same
  have atEq : b.time=a.time := same.trans t.symm
  clear p same u
  have unique : ∀ (es : Batch.Entries), Trace.Admissible es →
      b ∈ es → a ∈ es → b=a := by
    intro es ok
    induction ok with
    | nil => intro bad; cases bad
    | cons d ds _tail sep ih =>
      intro ib ia
      rcases List.mem_cons.mp ib with rfl|ib2
      · rcases List.mem_cons.mp ia with rfl|ia2
        · rfl
        · have hb := (sep a ia2).2
          rw [atEq] at hb
          omega
      · rcases List.mem_cons.mp ia with rfl|ia2
        · have ha := (sep b ib2).2
          rw [atEq] at ha
          omega
        · exact ih ib2 ia2
  exact unique _ tr j i

def payable (h : Story) (x : Harm) (e : Item Exit) : Option Nat :=
  let ix := Redress.timedLoss (original h) x
  if verified h x e then Redress.demand ix.1 h.cut ix.2 x.generalTests (lines h)
  else none

def Supported (h : Story) (x : Harm) (e : Item Exit) (n : Nat) :=
  let ix := Redress.timedLoss (original h) x
  Checked h x e ∧ Redress.consequence ix.1 h.cut ix.2 x.generalTests=some (obligation h x) ∧
    n + x.received = x.amount

theorem payable_iff (h x e n) : payable h x e=some n ↔ Supported h x e n := by
  let ix := Redress.timedLoss (original h) x
  by_cases k : Checked h x e
  · have q := (verified_iff ..).mpr k
    obtain ⟨_,_,_,_,le,tr,_,_,got⟩ := k
    have bal := (received_iff ..).mpr got
    have ok := (Trace.ordered_iff ..).mpr tr
    have val : volume (obligation h x) h.cut
        ((lines h).filter fun z => ix.2.atTime.through z.time) = x.received := bal
    change (if verified h x e then Redress.demand ix.1 h.cut ix.2 x.generalTests (lines h)
      else none)=some n ↔ _
    rw [if_pos q]
    change _ ↔ Checked h x e ∧ Redress.consequence ix.1 h.cut ix.2 x.generalTests =
      some (obligation h x) ∧ _
    rw [← verified_iff,q]
    cases t : Redress.consequence ix.1 h.cut ix.2 x.generalTests with
    | none => simp [Redress.demand,t,bind,Option.bind]
    | some b =>
      have j : obligation h x=b := ((Redress.cause ..).mp t).2.2.2
      subst b
      have units : (obligation h x).units=x.amount := rfl
      simp only [Redress.demand,t,bind,Option.bind,ok,if_true,val,units,Option.some.injEq,
        true_and]
      omega
  · simp [payable,verified_iff,k,Supported]

end Dogma.Exchange.DeviationPrice.Series
