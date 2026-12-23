import CodexBUnaResolucionParaTodos

/- Codex B · R232. Lema combinatorio independiente de Collatz.
   Una altura entera no negativa empieza en cero y en cada paso
   gana como mucho D. Si repetir color nunca aumenta la altura,
   no caben demasiados regresos cortos con descenso estricto. -/
namespace CodexBPresupuestoDeColores
variable {K D N i j : ℕ} {r : ℕ → ℕ} {c : ℕ → Fin K}
set_option maxHeartbeats 1600000

def Baja (c : ℕ → Fin K) (r : ℕ → ℕ) (N : ℕ) :=
  ∀ i j, i<j → j≤N → c i=c j → r j≤r i

def paleta (c : ℕ → Fin K) (i : ℕ) := (Finset.range (i+1)).image c

theorem incluye (c : ℕ → Fin K) (l : i≤j) : paleta c i⊆paleta c j :=
  Finset.image_subset_image (Finset.range_mono (by omega))

theorem limite (a : r 0=0) (s : ∀ i, r (i+1)≤r i+D)
    (h : Baja c r N) (l : i≤N) :
    r i+D≤D*(paleta c i).card := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [a,paleta]
    | succ i =>
      by_cases t : c (i+1)∈paleta c i
      · obtain ⟨j,k,e⟩ := Finset.mem_image.mp t
        have z := Finset.mem_range.mp k
        exact (Nat.add_le_add_right (h j _ z l e) D).trans
          ((ih j z (by omega)).trans (Nat.mul_le_mul_left D
            (Finset.card_le_card (incluye c z.le))))
      have v : paleta c (i+1) = insert (c (i+1)) (paleta c i) := by
        rw [paleta,Finset.range_add_one,Finset.image_insert];rfl
      rw [v,Finset.card_insert_of_notMem t,Nat.mul_succ]
      exact Nat.add_le_add_right ((s i).trans (ih i (by omega) (by omega))) D

theorem cota (a : r 0=0) (s : ∀ i, r (i+1)≤r i+D)
    (h : Baja c r N) (l : i≤N) : r i≤D*K := by
  have k : (paleta c i).card≤K := by simpa using Finset.card_le_univ (paleta c i)
  exact (Nat.le_add_right _ _).trans ((limite a s h l).trans (Nat.mul_le_mul_left _ k))

theorem par (c : ℕ → Fin K) (n : ℕ) :
    ∃ i j, n ≤ i ∧ i<j ∧ j≤n+K ∧ c i=c j := by
  obtain ⟨u,v,h,g⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (K+1)=>c (n+i.val)) (by simp)
  have e : u.val≠v.val := fun t=>h (Fin.ext t)
  rcases lt_or_gt_of_ne e with t|t
  · exact ⟨_,_,by omega,by omega,by omega,show c (n+u.val)=c (n+v.val) from g⟩
  exact ⟨_,_,by omega,by omega,by omega,show c (n+v.val)=c (n+u.val) from g.symm⟩

def bloques (K D : ℕ) := K*(D*K+1)+1
def plazo (K D : ℕ) := bloques K D*K

theorem cobra (a : r 0=0) (s : ∀ i, r (i+1)≤r i+D)
    (h : Baja c r N) (b : plazo K D≤N) :
    ∃ i j, i<j ∧ j≤N ∧ j ≤ i+K ∧ c i=c j ∧ r i≤r j := by
  let B := bloques K D
  have p (m : Fin B) : ∃ i j, m.val*K ≤ i ∧ i<j ∧ j≤(m.val+1)*K ∧ c i=c j := by
    rw [Nat.succ_mul]
    exact par c _
  choose u v g using p
  have e (m : Fin B) : v m≤N :=
    (g m).2.2.1.trans ((Nat.mul_le_mul_right K m.isLt).trans b)
  have k (m : Fin B) : r (u m)<D*K+1 :=
    Nat.lt_succ_of_le (cota a s h ((g m).2.1.le.trans (e m)))
  let F (m : Fin B) : Fin K × Fin (D*K+1) := (c (u m),⟨r (u m),k m⟩)
  obtain ⟨i,j,t,q⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp [B,bloques])
  have w : ∃ i j : Fin B, i.val<j.val ∧ F i=F j := by
    rcases lt_or_gt_of_ne (show i.val≠j.val from fun z=>t (Fin.ext z)) with l|l
    · exact ⟨_,_,l,q⟩
    exact ⟨_,_,l,q.symm⟩
  obtain ⟨m,n,l,q₁⟩ := w
  obtain ⟨x,y,z,o⟩ := g m
  have d : v m≤u n := z.trans ((Nat.mul_le_mul_right K l).trans (g n).1)
  have f : c (u m)=c (u n) := congrArg Prod.fst q₁
  have a₁ : r (u m)=r (u n) := congrArg (fun t=>t.2.val) q₁
  refine ⟨_,_,y,e m,by rw [Nat.succ_mul] at z;omega,o,?_⟩
  rw [a₁]
  rcases lt_or_eq_of_le d with r₀|r₀
  · exact h _ _ r₀ ((g n).2.1.le.trans (e n)) (o.symm.trans f)
  rw [r₀]

theorem sube (a : r 0=0) (s : ∀ i, r (i+1)≤r i+D)
    (b : plazo K D≤N)
    (h : ∀ i j, i<j → j≤N → j ≤ i+K → c i=c j → r j≤r i → r j<r i) :
    ∃ i j, i<j ∧ j≤N ∧ c i=c j ∧ r i<r j := by
  by_contra! g
  obtain ⟨i,j,l,k,t,q,w⟩ := cobra a s g b
  exact w.not_gt (h i j l k t q (g i j l k q))

end CodexBPresupuestoDeColores
#print axioms CodexBPresupuestoDeColores.limite
#print axioms CodexBPresupuestoDeColores.cota
#print axioms CodexBPresupuestoDeColores.par
#print axioms CodexBPresupuestoDeColores.cobra
#print axioms CodexBPresupuestoDeColores.sube

