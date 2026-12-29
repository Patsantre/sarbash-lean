import Dogma.MilestoneAccount


set_option autoImplicit false
namespace Dogma.Mercy.Milestones

def lift (x : Item Delivery) : Item Action := ⟨x.uid,x.deal,x.time,.receipt x.what⟩
def written (p : Part.File) (n : Nat) : Terms :=
  ⟨p.original,p.offer,n,p.untilAt,[]⟩
def contract (p : Part.File) (n : Nat) : Book :=
  ⟨written p n,written p n,p.rights,p.receipts.map lift,p.full⟩

theorem lift_money (xs) : money (xs.map lift)=xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases a
    simp [money,lift] at *
    exact ih

theorem lift_order (xs) : Trace.ordered (xs.map lift)=Trace.ordered xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,Trace.ordered,Trace.ordered,ih]
    have map (ys : List (Item Delivery)) (u : Item Action → Bool) :
        (ys.map lift).all u = ys.all (fun e => u (lift e)) := by
      induction ys with
      | nil => rfl
      | cons e es q => simp [List.all,q]
    rw [map]
    rfl

theorem visible (p n c) (h : Part.completeFile p c=true) :
    posted (contract p n) c=p.receipts.map lift := by
  simp only [Part.completeFile,Bool.and_eq_true,List.all_eq_true,and_assoc] at h
  have f (xs : List (Item Delivery)) (k : ∀ e ∈ xs, e.time.through c=true) :
      (xs.map lift).filter (fun x => x.time.through c)=xs.map lift := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      have l : (lift a).time.through c=true := k a (.head _)
      simp [List.filter,l,ih (fun _ m => k _ (.tail a m))]
  exact f _ (fun e m => (h.2.2.2.2.2 e m).2.2.1)

theorem amount_eq (p n c t) (h : Part.completeFile p c=true) :
    amountAt (contract p n) c t=Part.paid p t := by
  rw [amountAt,visible p n c h,lift_money]
  rfl

theorem admissible (p n c) (h : Part.completeFile p c=true) :
    valid (contract p n) c=true := by
  rw [valid_iff]
  have vis := visible p n c h
  simp only [Part.completeFile,Bool.and_eq_true,List.all_eq_true,and_assoc,
    bne_iff_ne,beq_iff_eq] at h
  refine ⟨h.1,h.2.2.1,?_,by simp [contract,written],?_,?_⟩
  · have l := h.2.2.2.1
    simp [contract,written,Moment.through,l]
  · rw [vis,← Trace.ordered_iff,Trace.ordered,Bool.and_eq_true,lift_order]
    refine ⟨List.all_eq_true.mpr ?_,h.2.1⟩
    intro e m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,v,_⟩ := h.2.2.2.2.2 x k
    simp only [Bool.and_eq_true,bne_iff_ne]
    exact ⟨Ne.symm u,v⟩
  · intro e m _
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    exact (line_iff ..).mp (h.2.2.2.2.2 _ k).2.2.2

theorem before (p c) (h : Part.completeFile p c=true) :
    Part.paid p p.offer.signed=0 := by
  have z (xs : List (Item Delivery)) (a : ∀ e ∈ xs, p.offer.signed.earlier e.time=true) :
      volume p.original p.offer.signed xs=0 := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      have lt := a e (.head _)
      have no : ¬ e.time.through p.offer.signed=true := by
        simp [Moment.earlier] at lt
        rw [Moment.through_iff]
        omega
      rw [volume,if_neg (fun y => no y.1),ih (fun x m => a _ (.tail _ m))]
  simp only [Part.completeFile,Bool.and_eq_true,List.all_eq_true,and_assoc] at h
  exact z _ (fun e m => (h.2.2.2.2.2 _ m).2.1)

def target (p : Part.File) := p.original.units-p.offer.remission
theorem date_eq (p c) (h : Part.completeFile p c=true) :
    whenDone (contract p (target p)) c=Part.applies p c := by
  have v := admissible p (target p) c h
  have ord := ((valid_iff ..).mp v).2.2.2.2.1
  have h0 := h
  simp only [Part.completeFile,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h0
  let f := contract p (target p)
  have plus : 0<target p := Nat.sub_pos_of_lt h0.2.2.2.2.2.1
  have no : reached f c (signing f.proposed)=false := by
    have zero : amountAt f c (signing f.proposed).time=0 :=
      (amount_eq p (target p) c p.offer.signed h).trans (before p c h)
    simp [reached,zero,show ¬ f.proposed.threshold≤0 from Nat.not_le.mpr plus]
  have step (e) : reached f c (lift e)=Part.reached p e := by
    have amt : amountAt f c (lift e).time=Part.paid p e.time := amount_eq _ _ _ _ h
    simp only [reached,amt,Part.reached]
    simp [f,lift,contract,written,target]
  have get (xs : List (Item Delivery)) :
      ((xs.map lift).find? (reached f c)).map Item.time=(xs.find? (Part.reached p)).map Item.time := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons,List.find?,step,List.find?]
      cases Part.reached p e
      · exact ih
      · rfl
  have o : Trace.ordered (signing f.proposed::posted f c)=true :=
    (Trace.ordered_iff ..).mpr ord
  have sig : decide (f.proposed=f.accepted)=true := decide_eq_true rfl
  change whenDone f c=_
  simp only [whenDone,sig,Bool.true_and,Part.applies,Trace.initial,o,h0.2.1,if_true,
    List.find?,no,Bool.false_eq_true,if_false]
  rw [show posted f c=p.receipts.map lift from visible _ _ _ h,get]
  rfl

theorem old (p c) (h : Part.completeFile p c=true) :
    account (contract p (target p)) c=Part.assess p c := by
  simp only [account,admissible _ _ _ h,if_true,date_eq p c h,amount_eq _ _ c _ h,Part.assess,h]
  cases Part.applies p c <;> rfl
end Dogma.Mercy.Milestones
