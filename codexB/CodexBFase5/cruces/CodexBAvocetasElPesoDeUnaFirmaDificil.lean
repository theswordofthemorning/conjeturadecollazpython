import CodexBAvocetasLaSumaSegunElPesoBinario

/- Codex B · R1189 · Avocetas. Los índices impares con peso suficiente para la lista nueva tienen una cota exponencial por suma ponderada entera. -/
namespace CodexBAvocetasElPesoDeUnaFirmaDificil
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaSumaSegunElPesoBinario (solo indice valor suma)

def candidatos (d : ℕ) :=
  (range (2^d)).filter fun i=>i%2=1 ∧ 2^d<4*3^(peso d i)

def factor := 2*209^2

theorem valor_alto (u : w≤d) (l : 2^d<4*3^w) :
    factor^d≤4*(valor 362 209 d w)^2 := by
  have v : (209^2)^w*(209^2)^(d-w)=(209^2)^d := by
    rw [←pow_add,Nat.add_sub_of_le u]
  unfold factor valor
  calc
    _ ≤ 4*3^w*(209^2)^d := by rw [mul_pow];exact Nat.mul_le_mul_right _ l.le
    _ = 4*(3*209^2)^w*(209^2)^(d-w) := by rw [mul_pow,←v];ring
    _ ≤ 4*(362^2)^w*(209^2)^(d-w) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [←pow_mul,←pow_mul,mul_comm 2 w,mul_comm 2 (d-w),pow_mul,pow_mul,mul_pow];ring

theorem uno (l : i∈candidatos d) :
    factor^d≤4*(solo 362 209 d i)^2 := by
  obtain ⟨z,u⟩ := (mem_filter.mp l).2
  rw [solo,ite_eq_left z]
  exact valor_alto (pocos ..) u

theorem suma_minima (s : (candidatos d).Nonempty) :
    ∃ m, factor^d≤4*m^2 ∧
      (candidatos d).card*m≤∑i∈range (2^d), solo 362 209 d i := by
  obtain ⟨i,l,u⟩ := exists_min_image _ (solo 362 209 d) s
  refine ⟨_,uno l,?_⟩
  calc
    _ = ∑ _j∈candidatos d, solo 362 209 d i := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ j∈candidatos d, solo 362 209 d j := sum_le_sum u
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

theorem cota (d : ℕ) :
    (candidatos (d+1)).card^2*factor^(d+1)≤4*362^2*(571^2)^d := by
  rcases (candidatos (d+1)).eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨m,l,v⟩ := suma_minima h
  rw [suma] at v
  calc
    _ ≤ (candidatos (d+1)).card^2*(4*m^2) := Nat.mul_le_mul_left _ l
    _ = 4*((candidatos (d+1)).card*m)^2 := by ring
    _ ≤ 4*(362*571^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm d 2];ring

end CodexBAvocetasElPesoDeUnaFirmaDificil
#print axioms CodexBAvocetasElPesoDeUnaFirmaDificil.valor_alto
#print axioms CodexBAvocetasElPesoDeUnaFirmaDificil.uno
#print axioms CodexBAvocetasElPesoDeUnaFirmaDificil.suma_minima
#print axioms CodexBAvocetasElPesoDeUnaFirmaDificil.cota
