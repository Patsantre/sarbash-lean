import Dogma.GuaranteeClosing



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing

structure Shown where
  person : Person
  paper : Certificate.Paper
  original : Evidence
  whenSeen : Moment

def inHand (x : File) (s : Shown) :=
  let a := x.source
  s.person==(text a).parties.named && s.paper==page a && s.original==.yes && s.whenSeen==a.cut &&
    !(a.items.any (fun v => restored (text a) (atIssue a) a.cut v && v.item.item==.issuedInstrument))

def compare (r : Reading) (x : File) (s : Shown) :=
  (report r x).map fun z => (inHand x s,z.1)

theorem evidence_iff (r x s y) : compare r x s=some (true,y) ↔
    Fit r x ∧ (y=true ↔ Ended r x x.source.cut) ∧
    s.person=(text x.source).parties.named ∧ s.paper=page x.source ∧ s.original=.yes ∧
    s.whenSeen=x.source.cut ∧
    ¬∃ v ∈ x.source.items, restored (text x.source) (atIssue x.source) x.source.cut v=true ∧
      v.item.item=.issuedInstrument := by
  have z : reasons r x x.source.cut=y ↔ (y=true ↔ Ended r x x.source.cut) := by
    rw [←reasons_iff]; cases reasons r x x.source.cut <;> cases y <;> simp
  have f (xs : List Delivery) (p : Delivery → Bool) :
      (!xs.any p)=true ↔ ¬∃ v ∈ xs,p v=true := by
    rw [←List.any_eq_true]; cases xs.any p <;> decide
  cases h : valid r x
  · simp [compare,report,h,←fit_iff]
  · simp only [compare,report,h,if_true,Option.map,Option.some.injEq,Prod.mk.injEq,
      ←fit_iff,true_and,z,inHand,Bool.and_eq_true,beq_iff_eq,f]
    simp only [Bool.and_eq_true,beq_iff_eq,and_assoc,and_comm,and_left_comm]

theorem link {r x s y} (h : compare r x s=some (true,y)) :
    Certificate.Verified s.paper (text x.source).parties.guarantor x.source.marks .yes := by
  obtain ⟨fit,_,_,hs,_⟩ := (evidence_iff ..).mp h
  rw [hs]
  have validPaper := fit.2.2.2.2.2.2.1
  exact ((Certificate.nominal ..).mp validPaper).1

theorem sameDebt (x r s u d b a c) (p : compare r x s=some (d,b))
    (q : compare r x u=some (a,c)) : b=c := by
  cases h : report r x <;> simp [compare,h] at p q
  exact p.2.symm.trans q.2

theorem sufficient {r x} (h : Fit r x) (k : paid (used r x)=x.source.limit) :
    report r x=some (true,x.source.limit,audit r x) := by
  exact (complete ..).mpr ⟨h,iff_of_true rfl (Or.inl k),k.symm,rfl⟩

theorem count {r x y n hs} (h : report r x=some (y,n,hs))
    (notTime : x.source.cut.day≤(text x.source).last) (noWill : ¬ ByChoice r x x.source.cut) :
    (y=true ↔ n=x.source.limit) ∧ n≤x.source.limit := by
  obtain ⟨fit,e,m,_⟩ := (complete ..).mp h
  have a : paid (used r x) ≤ x.source.limit := fit.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  rw [m, e]
  exact ⟨⟨fun w => w.resolve_right (not_or.mpr ⟨Nat.not_lt.mpr notTime,noWill⟩),Or.inl⟩,a⟩

end Dogma.Guarantee.End.Accord.Closing
