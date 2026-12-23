import CodexBCocientesDensos
import CodexBColocacionEnDieciocho

/- Codex B · El número de impares y el de divisiones se pueden
   elegir para obtener cualquier intervalo de razones, incluso
   después de fijar todos los tritos pedidos de la llegada. -/
namespace CodexBGiroDeDosCasillas
open CodexBCocientesDensos (denso)
open CodexBVentanaTernaria (largo periodo)
open CodexBColocacionEnDieciocho (coloca)
open CodexBUltimoBrazo (V)
variable {s c a b j w : ℕ} {L U z : ℝ}
set_option maxHeartbeats 1800000

theorem giro (c s : ℕ) :
    ∃ b, ∀ n : ℕ, 3^(c+1)∣2^(b+largo c*n)*V s+1 := by
  let m := 3^(c+1)
  have d : 0<m := by unfold m;positivity
  have r : 3∣m := dvd_pow_self 3 (by omega : c+1≠0)
  obtain ⟨b,_,t⟩ := coloca (a:=m-1) (u:=V s) (by omega) (by unfold V;omega) c
  refine ⟨b,fun n=>?_⟩
  have e : 2^(b+largo c*n) ≡ 2^b [MOD m] := by
    rw [pow_add,pow_mul]
    have a1 := ((periodo c).pow n).mul_left (2^b)
    rw [one_pow,mul_one] at a1
    exact a1
  have v := ((e.mul_right (V s)).trans t).add_right 1
  rw [Nat.sub_add_cancel d] at v
  apply Nat.dvd_of_mod_eq_zero
  exact Eq.trans v (Nat.mod_self _)

theorem distintos (D : ℕ) : ∀ i j : ℕ, 0 < i → ((3:ℝ)/2)^i≠((2:ℝ)^D)^j := by
  intro i j h e
  rw [div_pow,←pow_mul,div_eq_iff (by positivity),←pow_add] at e
  have t : (3:ℕ)^i=2^(D*j+i) := by exact_mod_cast e
  have v : 2∣(3:ℕ)^i := by rw [t];exact dvd_pow_self 2 (by omega)
  exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow v)

noncomputable def escala (a b : ℕ) := ((3:ℝ)/2)^a/(3*2^b)
noncomputable def altura (j w : ℕ) := (3:ℝ)^w/2^j
noncomputable def razon (j w a b : ℕ) := altura j w * escala a b

theorem razon_ley (j w a b : ℕ) : razon j w a b =
    (3:ℝ)^(w+a)/(3*2^(j+a+b)) := by
  unfold razon altura escala
  rw [div_pow,pow_add,pow_add,pow_add]
  field_simp

theorem elige (c s A : ℕ) (v : 0<z) (h : 0<L) (p : L<U) :
    ∃ a b, A≤a ∧ 3^(c+1)∣2^b*V s+1 ∧ L<z*escala a b ∧ z*escala a b<U := by
  obtain ⟨d,f⟩ := giro c s
  have D : 0<largo c := by unfold largo;positivity
  let R := z*escala A d
  have R0 : 0<R := by unfold R escala;positivity
  obtain ⟨i,k,h1,h2⟩ := denso (by norm_num : 1<(3:ℝ)/2)
    (one_lt_pow₀ (by norm_num : 1<(2:ℝ)) D.ne') (distintos _)
    (div_pos h R0) (div_lt_div_of_pos_right p R0)
  refine ⟨A+i,d+largo c*k,by omega,f k,?_⟩
  rw [show z*escala (A+i) (d+largo c*k) = (((3:ℝ)/2)^i/(2^largo c)^k)*R by
    unfold R escala;rw [pow_add,pow_add,pow_mul];ring]
  exact ⟨(div_lt_iff₀ R0).mp h1,(lt_div_iff₀ R0).mp h2⟩

end CodexBGiroDeDosCasillas
#print axioms CodexBGiroDeDosCasillas.giro
#print axioms CodexBGiroDeDosCasillas.distintos
#print axioms CodexBGiroDeDosCasillas.razon_ley
#print axioms CodexBGiroDeDosCasillas.elige
