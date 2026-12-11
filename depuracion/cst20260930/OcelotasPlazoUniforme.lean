import OcelotasLogaritmosPrecisos
import OcelotasResiduosFinito

namespace OcelotasPlazoUniforme
open Real Ocelotas

/-- Bajo un suelo N se puede cargar cada +1 a su propia salida impar. -/
theorem producto_suelo (N k x : ℕ) (hN : 0<N)
    (suelo : ∀ t<k, N ≤ T^[t] x) :
    (2:ℝ)^k*(T^[k] x : ℝ) ≤ (3+1/(N:ℝ))^(S k x)*x := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hbase : (0:ℝ) ≤ 3+1/(N:ℝ) := by positivity
  induction k generalizing x with
  | zero => simp [S]
  | succ k ih =>
    have hx : N≤x := by simpa using suelo 0 (Nat.zero_lt_succ _)
    have hf : ∀ t<k, N≤T^[t] (T x) := by
      intro t ht
      simpa only [Function.iterate_succ_apply] using suelo (t+1) (by omega)
    have hh := ih (T x) hf
    have paso : (2:ℝ)*(T x:ℝ) ≤ (3+1/(N:ℝ))^(x%2)*x := by
      by_cases e : x%2=0
      · simpa [e] using (show (2:ℝ)*(T x:ℝ)≤x by exact_mod_cast (T_par e).le)
      · have ho : x%2=1 := by omega
        have he : (2:ℝ)*(T x:ℝ)=3*(x:ℝ)+1 := by exact_mod_cast T_impar ho
        have hr : (1:ℝ)≤(x:ℝ)/N := (one_le_div hn).mpr (by exact_mod_cast hx)
        rw [ho,pow_one,he]
        rw [add_mul]
        apply add_le_add_right
        simpa [div_eq_mul_inv,mul_comm] using hr
    rw [Function.iterate_succ_apply,S,pow_add,pow_succ]
    calc
      _ = 2*((2:ℝ)^k*(T^[k] (T x):ℝ)) := by ring
      _ ≤ 2*((3+1/(N:ℝ))^(S k (T x))*(T x:ℝ)) := by linarith
      _ = (3+1/(N:ℝ))^(S k (T x))*(2*(T x:ℝ)) := by ring
      _ ≤ _ := by
        simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left paso (pow_nonneg hbase (S k (T x)))

/-- Si el primer cruce no desciende, la proporción de impares cae en un
intervalo explícito que depende del suelo inferior certificado. -/
theorem intervalo {N n k : ℕ} (hN : 0<N) (hn : N≤n)
    (hk : PrimerCruce n k) (fallo : n≤T^[k] n) :
    (S k n:ℝ)*log 3 < (k:ℝ)*log 2 ∧
    (k:ℝ)*log 2 ≤ (S k n:ℝ)*(log 3+1/(3*N)) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have b : (0:ℝ)<3+1/(N:ℝ) := by positivity
  have hp := producto_suelo N k n hN (fun t ht => hn.trans (OcelotasContador.no_desciende_antes hk ht))
  have fin : (2:ℝ)^k*n ≤ (3+1/(N:ℝ))^(S k n)*n :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast fallo) (by positivity)).trans hp
  have he := le_of_mul_le_mul_right fin hn'
  have ha : (3:ℝ)^(S k n)<2^k := by exact_mod_cast hk.2
  have h₁ := Real.log_lt_log (by positivity) ha
  have h₂ := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow] at h₁ h₂
  have h₃ := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(3*N) by positivity)
  have h₄ : (3+1/(N:ℝ))=3*(1+1/(3*N)) := by field_simp
  rw [h₄,Real.log_mul (by norm_num) (by positivity)] at h₂
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

def Cubierto (N : ℕ) := ∀ n k, 2≤n → n≤N → PrimerCruce n k → T^[k] n<n

/-- Dos vecinos de Farey excluyen a la vez todos los tiempos menores
que la suma de sus denominadores. -/
theorem plazo {N a b c d n k : ℕ} (cert : Cubierto N) (hN : 0<N)
    (det : b*c=a*d+1)
    (izq : (a:ℝ)*(log 3+1/(3*N)) < (b:ℝ)*log 2)
    (der : (d:ℝ)*log 2 < (c:ℝ)*log 3)
    (hn : 2≤n) (hk : PrimerCruce n k) (reloj : k<b+d) : T^[k] n<n := by
  by_cases hnN : n≤N
  · exact cert n k hn hnN hk
  by_contra! hf
  obtain ⟨h₁,h₂⟩ := intervalo hN (by omega : N≤n) hk hf
  have hne : k≠0 := by
    intro e
    have hbad := hk.2
    simp [e,S] at hbad
  have hk0 := Nat.pos_of_ne_zero hne
  have kr : (0:ℝ)<k := by exact_mod_cast hk0
  have l3 : (0:ℝ)<log 3 := Real.log_pos (by norm_num)
  have L : (0:ℝ)<log 3+1/(3*N) := by positivity
  have hi : a*k < b*(S k n) := by
    have h : ((a:ℝ)*k)*(log 3+1/(3*N)) < ((b:ℝ)*S k n)*(log 3+1/(3*N)) := by
      nlinarith only [mul_lt_mul_of_pos_left izq kr,
                      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b)]
    exact_mod_cast (lt_of_mul_lt_mul_right h L.le)
  have hs : d*(S k n) < c*k := by
    have h : ((d:ℝ)*S k n)*log 3 < ((c:ℝ)*k)*log 3 := by
      nlinarith only [mul_lt_mul_of_pos_left der kr,
                      mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg d)]
    exact_mod_cast (lt_of_mul_lt_mul_right h l3.le)
  have e := congrArg (fun z : ℕ => z*k) det
  change b*c*k=(a*d+1)*k at e
  nlinarith only [e,Nat.mul_le_mul_left d (show a*k+1≤b*S k n from hi),
                    Nat.mul_le_mul_left b (show d*S k n+1≤c*k from hs),reloj]

open OcelotasLogaritmosPrecisos

theorem certificado {n k : ℕ} (hn : 2≤n) (hk : PrimerCruce n k) (h : k≤13132) :
    T^[k] n<n := by
  apply plazo (N:=4912740) (a:=7621) (b:=12079) (c:=665) (d:=1054) _ (by decide)
    (by decide) _ _ hn hk (by omega)
  · exact fun _ _ hn hN hk => OcelotasResiduosFinito.descenso_finito hn hN hk
  · norm_num
    linarith [log_tres_cotas.2,log_dos_cotas.1]
  · norm_num
    linarith [log_tres_cotas.1,log_dos_cotas.2]

theorem con_censo {n k : ℕ} (cert : Cubierto 700000000000)
    (hn : 2≤n) (hk : PrimerCruce n k) (h : k≤301993) : T^[k] n<n := by
  apply plazo (a:=79335) (b:=125743) (c:=111202) (d:=176251) cert (by decide)
    (by decide) _ _ hn hk (by omega)
  · norm_num
    linarith [log_tres_cotas.2,log_dos_cotas.1]
  · norm_num
    linarith [log_tres_cotas.1,log_dos_cotas.2]

theorem con_cobertura_RT {n k : ℕ} (cert : Cubierto 28000000000000000000)
    (hn : 2≤n) (hk : PrimerCruce n k) (h : k≤10439860590) : T^[k] n<n := by
  apply plazo (a:=397573379) (b:=630138897) (c:=6189245291) (d:=9809721694)
    cert (by decide) (by decide) _ _ hn hk (by omega)
  · norm_num
    linarith [log_tres_cotas.2,log_dos_cotas.1]
  · norm_num
    linarith [log_tres_cotas.1,log_dos_cotas.2]

end OcelotasPlazoUniforme

#print axioms OcelotasPlazoUniforme.producto_suelo
#print axioms OcelotasPlazoUniforme.intervalo
#print axioms OcelotasPlazoUniforme.plazo
#print axioms OcelotasPlazoUniforme.certificado
#print axioms OcelotasPlazoUniforme.con_censo
#print axioms OcelotasPlazoUniforme.con_cobertura_RT
