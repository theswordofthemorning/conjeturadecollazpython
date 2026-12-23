import CodexBPrecioPrefijo
import CodexBPruebaUnica

/- Codex B · Un prefijo dado, un bloque de pasos pares y un bloque
   de pasos impares. En el segundo bloque el precio sube hasta el
   último paso. El precio anterior es exactamente dos tercios. -/
namespace CodexBPatronPrefijo
open Salidas Reinicios CodexBPrecioPrefijo CodexBEntradasFijas
open CodexBSubidaPar CodexBPruebaUnica CodexBTroncoPar
variable {a A J K x y z i c m d n : ℕ} {v : ℝ}

def Copia (a J K x : ℕ) := ∃ t, x=a+2^J*3^K*t

def Patron (A J c m : ℕ) := ∃ d z, c=d+m ∧ iterar J A=2^d*z ∧ 2^m∣z+1

theorem elige (a J K : ℕ) (l : m≤c) : ∃ A, Copia a J K A ∧ Patron A J c m := by
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at f
  subst c
  have g : Nat.Coprime (3^(peso J a+K)) (2^(d+m)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨t,w⟩ := resuelve g (by positivity) (iterar J a+2^d)
  rw [pow_add,add_right_comm] at w
  obtain ⟨u,p⟩ := w
  have h : 2^d∣iterar J a+3^(peso J a+K)*t :=
    (Nat.dvd_add_left (dvd_refl (2^d))).mp (by rw [p];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨z,e⟩ := h
  refine ⟨_,⟨t,rfl⟩,d,z,rfl,(prefijo _ _ _ _).1.trans e,u,?_⟩
  rw [e,mul_assoc] at p
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) (by rw [mul_add,mul_one];exact p)

theorem ultimo (w : 0<m) (t : 2^m∣z+1) : iterar m z%3=2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  have h := peso_lleno t
  rw [Nat.succ_eq_add_one,Cota.sumaPeso] at h
  have f := Cota.tope n z
  simp [peso] at h
  rw [Nat.succ_eq_add_one,CodexBVisita.paso]
  exact (CodexBCima.crece (by omega : iterar n z%2=1)).2

theorem final (s : Patron A J c m) (h : 0<m) :
    peso (J+c) A=peso J A+m ∧ iterar (J+c) A%3=2 := by
  obtain ⟨d,z,rfl,f,u⟩ := s
  obtain ⟨q,r⟩ := CodexBPaso.quitar_pares d z
  rw [Cota.sumaPeso,sumar,f,Cota.sumaPeso,sumar,q,r,peso_lleno u,zero_add]
  exact ⟨rfl,ultimo h u⟩

theorem impar (v : i<m) :
    coste m m*(3/2)≤coste i i := by
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show i+1≤m by omega)
  rw [f,producto (i+1) d,producto i 1]
  have r : coste d d≤1 := by
    rw [coste,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.pow_le_pow_left (by decide : 2≤3) d
  have k : coste 1 1=2/3 := by norm_num [coste]
  rw [k]
  linarith only [mul_le_mul_of_nonneg_left r (positivo i i).le]

theorem corte (s : Patron A J c m) (p : ∀ i≤J, v<coste i (peso i A))
    (t : v<coste (J+c) (peso J A+m)*(3/2)) : Antes A (J+c) v := by
  obtain ⟨d,z,rfl,f,u⟩ := s
  intro i l
  rcases le_or_gt i J with h|h
  · exact p _ h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [Cota.sumaPeso,f,producto]
  rcases le_or_gt i d with h|h
  · have w := peso_le (2^d*z) h
    rw [(CodexBPaso.quitar_pares _ _).2] at w
    have a : 1≤coste i (peso i (2^d*z)) := by
      rw [Nat.eq_zero_of_le_zero w,coste,pow_zero,Nat.cast_one,div_one]
      exact_mod_cast (by positivity : 0<2^i)
    exact (p _ le_rfl).trans_le (le_mul_of_one_le_right (positivo _ _).le a)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have v' : j<m := by omega
  obtain ⟨q,r⟩ := CodexBPaso.quitar_pares d z
  have k := peso_lleno (dvd_trans (pow_dvd_pow 2 v'.le) u)
  rw [Cota.sumaPeso,q,r,k,producto]
  rw [producto,←zero_add m] at t
  exact t.trans_le (by
    have r := mul_le_mul_of_nonneg_left (impar v') (mul_pos (positivo J (peso J A)) (positivo d 0)).le
    rw [zero_add,show coste (d+m) m=coste d 0*coste m m by simpa using producto d m 0 m]
    simpa [mul_assoc] using r)

end CodexBPatronPrefijo

#print axioms CodexBPatronPrefijo.elige
#print axioms CodexBPatronPrefijo.final
#print axioms CodexBPatronPrefijo.corte

