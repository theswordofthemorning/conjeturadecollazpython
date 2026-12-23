import CodexBUmbralDeUnaRuta

/- Codex B · En intervalos de origen arbitrario, los viajeros con
   recorridos de longitud al menos logarítmica son ya menos que
   cualquier fracción fija de la raíz cuadrada a gran escala. -/
namespace CodexBMenosQueLaRaiz
open CodexBVentanaDeRutas CodexBUmbralDeUnaRuta
variable {s n k d : ℕ}

def nivel (k : ℕ) := Nat.log 16384 k

theorem escala (h : 0<k) : 16384^nivel k≤k ∧ k≤ancho (nivel k) := by
  refine ⟨Nat.pow_log_le_self _ h.ne',?_⟩
  have l := Nat.lt_pow_succ_log_self (by decide : 1<16384) k
  rw [ancho,pow_mul]
  rw [pow_succ,mul_comm] at l
  exact l.le.trans (Nat.mul_le_mul_right (16384^nivel k) (by decide : 16384≤589824))

theorem exponente (h : 0<k) (s : ℕ) :
    (ventana (larga (nivel k)) s k).card^55≤802400^55*k^27 := by
  obtain ⟨a,b⟩ := escala h
  calc
    _ ≤ (802400*117^nivel k)^55 := Nat.pow_le_pow_left (limite b s) _
    _ = 802400^55*(117^55)^nivel k := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm (nivel k)]
    _ ≤ 802400^55*(16384^27)^nivel k := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide) _)
    _ = 802400^55*(16384^nivel k)^27 := by rw [←pow_mul,←pow_mul,mul_comm 27]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)

theorem cada_cuatro (g : 4*d≤n) : 2^d*(117^n)^2≤16384^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  calc
    _ = (2*(117^4)^2)^d*(117^j)^2 := by
      have e (b : ℕ) : (b^d)^2=(b^2)^d := by rw [←pow_mul,←pow_mul,mul_comm d]
      rw [pow_add,pow_mul,mul_pow,mul_pow,e,mul_assoc]
    _ ≤ (16384^4)^d*16384^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by
        rw [←pow_mul,mul_comm,pow_mul];exact Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [pow_add,pow_mul]

theorem uniforme (D : ℕ) :
    ∃ K, ∀ k≥K, ∀ s, D*(ventana (larga (nivel k)) s k).card^2<k := by
  let d := Nat.log 2 (D*802400^2)+1
  have g : D*802400^2<2^d := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨16384^(4*d),fun k h s=>?_⟩
  have l : 4*d≤nivel k := Nat.le_log_of_pow_le (by decide) h
  obtain ⟨a,b⟩ := escala (lt_of_lt_of_le (by positivity) h)
  calc
    _ ≤ D*(802400*117^nivel k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limite b s) _)
    _ = D*802400^2*(117^nivel k)^2 := by rw [mul_pow,mul_assoc]
    _ < 2^d*(117^nivel k)^2 := Nat.mul_lt_mul_of_pos_right g (by positivity)
    _ ≤ 16384^nivel k := cada_cuatro l
    _ ≤ _ := a

theorem ilimitadas (D : ℕ) :
    ∃ K, ∀ k≥K, ∀ s, D*(ventana ilimitada s k).card^2<k := by
  obtain ⟨K,a⟩ := uniforme D
  exact ⟨K,fun k h s=>(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Finset.card_le_card (incluye _ _ _)) _)).trans_lt (a k h s)⟩

end CodexBMenosQueLaRaiz
#print axioms CodexBMenosQueLaRaiz.exponente
#print axioms CodexBMenosQueLaRaiz.cada_cuatro
#print axioms CodexBMenosQueLaRaiz.uniforme
#print axioms CodexBMenosQueLaRaiz.ilimitadas
