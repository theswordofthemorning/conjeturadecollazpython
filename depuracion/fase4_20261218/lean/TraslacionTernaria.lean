import TernasFisicas

/- Una fusión de estados uniformiza a la vez todas las traslaciones
   del origen por una misma z. Se conserva el peso de la palabra. -/
namespace TraslacionTernaria
open Finset Fuse Fuse.Linear Fuse.Couple Salidas Reinicios
open scoped Classical
noncomputable section
variable {a b k r m : ℕ} {p q : Pt}

def numerador (k a r : ℕ) (z : ℤ) : ℤ :=
  2^k*(iterar k (a+r):ℤ) + 3^peso k (a+r)*(z-r)

theorem semilla (a r : ℕ) (z : ℤ) : numerador 0 a r z = a+z := by
  simp [numerador,peso,iterar]

theorem siguiente (k a r : ℕ) (z : ℤ) :
    numerador (k+1) a r z =
      3^(iterar k (a+r)%2)*numerador k a r z +
        2^k*((iterar k (a+r)%2:ℕ):ℤ) := by
  have h (x : ℕ) : (2:ℤ)*(T x:ℤ) = 3^(x%2)*(x:ℤ) + (↑(x%2):ℤ) := by
    unfold T
    rcases Nat.mod_two_eq_zero_or_one x with he|he <;> rw [he] <;> norm_num <;> omega
  unfold numerador
  rw [Salidas.sumar,Cota.sumaPeso,pow_succ (2:ℤ) k,pow_add (3:ℤ)]
  simp only [peso,iterar,add_zero]
  rw [mul_assoc ((2:ℤ)^k),h]
  ring

theorem misma_palabra (h : walk k r (0,a) = walk k r (0,b)) :
    peso k (a+r) = peso k (b+r) ∧
    ∀ z : ℤ, numerador k a r z = numerador k b r z := by
  have e := TresPistas.palabra (p:=(0,a)) (q:=(0,b)) (k:=k) (x:=r) (y:=r) h rfl
  simp only [lift,pow_zero,one_mul,zero_add] at e
  exact ⟨e.2, fun z => by rw [numerador,numerador,e.1,e.2]⟩

theorem despues (h : walk k r p = walk k r q) (i : ℕ) :
    iterar (k+i) (lift p r) = iterar (k+i) (lift q r) := by
  have e := TresPistas.palabra (p:=p) (q:=q) (k:=k) (x:=r) (y:=r) h rfl
  rw [Salidas.sumar,Salidas.sumar,e.1]

theorem fallos (hm : 0<m) (p q : Pt) (F : ℕ → Prop)
    (hF : ∀ r, walk (m^2) r p = walk (m^2) r q → ¬ F r) :
    (m:ℝ) * ((#{r ∈ range (2^(m^2)) | F r}:ℝ) / (2:ℝ)^(m^2)) ≤
      2^5200 * (1+gap p q+size 0 p q) := by
  have a := fair_tail (p:=p) (q:=q) (x:=0) hm
    (by simp [v]) (by simp [v])
  apply le_trans _ a
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold survive
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sum_boole]
  refine sum_le_sum fun r _ => ?_
  split
  · rename_i hf
    rw [ite_eq_right (fun e => hF r e hf)]
  · split <;> norm_num

def separa (k a b r : ℕ) : Prop :=
  peso k (a+r) ≠ peso k (b+r) ∨ ∃ z, numerador k a r z ≠ numerador k b r z

theorem raras (hm : 0<m) (a b : ℕ) :
    (m:ℝ) * ((#{r ∈ range (2^(m^2)) | separa (m^2) a b r}:ℝ) / (2:ℝ)^(m^2)) ≤
      2^5200 * (1+Real.sqrt (a:ℝ)+Real.sqrt (b:ℝ)) := by
  have e := fallos hm (0,a) (0,b) (separa (m^2) a b) (by
    intro r hr h
    obtain ⟨hw,he⟩ := misma_palabra hr
    rcases h with h|⟨z,h⟩
    · exact h hw
    · exact h (he z))
  simpa [size,gap,v,add_assoc] using e

#print axioms semilla
#print axioms siguiente
#print axioms misma_palabra
#print axioms despues
#print axioms fallos
#print axioms raras
end
end TraslacionTernaria
