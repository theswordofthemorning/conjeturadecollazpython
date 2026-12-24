import CodexBAvocetasUnCambioDeEstadoPorImpar

/- Codex B · R1220 · Avocetas. Para dos columnas de igual peso y altura, llegar al final sin fallo certifica salidas idénticas. El estado de llegada mide la distancia con signo. -/
namespace CodexBAvocetasLaDivisibilidadDeLaDiferencia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)

theorem retira (h : (2:ℤ)^d*c₀=3^w*c₁) : ∃r : ℤ, c₀=3^w*r := by
  induction w generalizing c₀ with
  | zero => exact ⟨c₀,by simp⟩
  | succ w ih =>
    rw [pow_succ',mul_assoc 3] at h
    have p := quita (k:=d) (c₀:=c₀) (by omega)
    have e : 3*(c₀/3)=c₀ := by omega
    have b : (2:ℤ)^d*(c₀/3)=3^w*c₁ := by
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      rw [mul_left_comm 3,e,h]
    obtain ⟨r,z⟩ := ih b
    exact ⟨r,by rw [pow_succ',mul_assoc,←z,e]⟩

theorem pequeno (u : y<3^w) (v : z<3^w) (h : (2:ℤ)^d*(y-z)=3^w*c₀) : y=z := by
  obtain ⟨r,e⟩ := retira h
  have a : (y : ℤ)<3^w := by exact_mod_cast u
  have b : (z : ℤ)<3^w := by exact_mod_cast v
  rcases lt_trichotomy r 0 with l|l|l
  · have t := mul_le_mul_of_nonneg_left (by omega : r≤(-1:ℤ)) (by positivity : (0:ℤ)≤3^w)
    rw [mul_neg_one] at t
    omega
  · rw [l,mul_zero] at e
    omega
  have t := mul_le_mul_of_nonneg_left (by omega : (1:ℤ)≤r) (by positivity : (0:ℤ)≤3^w)
  rw [mul_one] at t
  omega

theorem peso_entero (f : Firma d i w y) :
    (2:ℤ)^d*y=3^w*i+suma (palabra d i) := by
  exact_mod_cast formula f

theorem comparar (f : Firma d i w y) (g : Firma d j w z) :
    lee (palabra d i) (palabra d j) 0=some c₀ ↔ y=z ∧ c₀=(j:ℤ)-i := by
  have q : (palabra d i).length=(palabra d j).length := by
    rw [longitud,longitud,f.cuenta,g.cuenta]
  rw [lectura q,balance,longitud,f.cuenta,mul_zero,zero_add]
  have a := peso_entero f
  have b := peso_entero g
  constructor
  · intro h
    have l := pequeno (limite f) (limite g)
      (d:=d) (c₀:=(i:ℤ)-j+c₀) (by linear_combination a-b+h)
    subst z
    refine ⟨rfl,?_⟩
    apply mul_left_cancel₀ (by positivity : (3:ℤ)^w≠0)
    linear_combination b-a-h
  rintro ⟨rfl,rfl⟩
  linear_combination b-a

end CodexBAvocetasLaDivisibilidadDeLaDiferencia
#print axioms CodexBAvocetasLaDivisibilidadDeLaDiferencia.retira
#print axioms CodexBAvocetasLaDivisibilidadDeLaDiferencia.pequeno
#print axioms CodexBAvocetasLaDivisibilidadDeLaDiferencia.peso_entero
#print axioms CodexBAvocetasLaDivisibilidadDeLaDiferencia.comparar
