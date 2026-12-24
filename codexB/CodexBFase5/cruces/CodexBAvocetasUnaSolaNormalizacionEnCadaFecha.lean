import CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos

/- Codex B · R1697 · Avocetas. Cualquier producto que permanezca en el intervalo de fases da ya la fase exacta de la fecha siguiente. Dos fechas distintas nunca tienen la misma fase. -/
namespace CodexBAvocetasUnaSolaNormalizacionEnCadaFecha
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)

theorem unica (a : 1/3<factor i w) (b : factor i w≤1) : minimo i=w := by
  rw [factor,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul] at a
  rw [factor,div_le_iff₀ (by positivity),one_mul] at b
  have y : 3^w<2^i*3 := by exact_mod_cast a
  have u : minimo i≤w := minimo_le.mpr (by exact_mod_cast b)
  have x : 3^w<3^(minimo i+1) := y.trans_le (by
    rw [pow_succ];exact Nat.mul_le_mul_right _ (piso i))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp x
  omega

theorem llega (a : 1/3<fase i*factor j w) (b : fase i*factor j w≤1) :
    fase (i+j)=fase i*factor j w := by
  unfold fase at a b ⊢
  rw [←suma] at a b ⊢
  rw [unica a b]

theorem cambia (i j : ℕ) :
    fase (i+j)=fase i*factor j (minimo (i+j)-minimo i) := by
  rw [fase,fase,←suma,Nat.add_sub_of_le (monotono (by omega))]

theorem diferente (l : 0<j) (i : ℕ) : fase (i+j)≠fase i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  intro e
  rw [cambia] at e
  have t := mul_left_cancel₀ (positiva i (minimo i)).ne' (e.trans (mul_one (fase i)).symm)
  rw [factor,div_eq_iff (by positivity),one_mul] at t
  exact distinta j _ (by exact_mod_cast t)

end CodexBAvocetasUnaSolaNormalizacionEnCadaFecha
#print axioms CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.unica
#print axioms CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.llega
#print axioms CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.cambia
#print axioms CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.diferente
